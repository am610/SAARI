"""Resolve the large resultant factors using exact tenth derivative tests.

The certificate covers every real parameter root of either stored factor of
degree 347. It does not assert a result for every rectangle.
"""

import argparse
import json
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

from rectangle_family import B, C, P, Q, coefficient_strings, modular_coprimality
from rectangle_pilot import require
from rectangle_symbolic import (
    RATIO, U, family_derivatives, rational_sign_certificate, solve_field_linear,
)


def reduced_even_numerators(derivatives, zero_mode, orders=(6, 10)):
    """Clear the common Cramer denominator without dividing by a leading coefficient."""
    K, u = field((U,), QQ)
    R, t = ring((RATIO,), K.to_domain())
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]
    rows = []
    for polynomial in (polynomials[1], polynomials[3]):
        rows.append((K.from_expr(polynomial.coeff_monomial(B**2))
                     + K.from_expr(polynomial.coeff_monomial(B * C)) * t
                     + K.from_expr(polynomial.coeff_monomial(C**2)) * t**2,
                     R.ground_new(K.from_expr(polynomial.coeff_monomial(Q**2 if zero_mode == P else P**2))),
                     R.ground_new(K.from_expr(polynomial.coeff_monomial(1)))))
    (a, b, e), (c, d, f) = rows
    divisor, numerator_x, numerator_w = a * d - b * c, -e * d + b * f, -a * f + c * e
    require(numerator_x.degree() == 0, "Cramer's numerator must be independent of the velocity ratio")
    result = []
    for order in orders:
        total_degree = order // 2 - 1
        numerator = R.zero
        for (ib, ic, ip, iq), coefficient in polynomials[order - 1].terms():
            if (ip if zero_mode == P else iq):
                continue
            mode_power = iq if zero_mode == P else ip
            require((ib + ic) % 2 == mode_power % 2 == 0, "Unexpected odd velocity power")
            k, j = (ib + ic) // 2, mode_power // 2
            numerator += (K.from_expr(coefficient) * t**ic * numerator_x**k * numerator_w**j
                          * divisor**(total_degree - k - j))
        polynomial = sp.Poly(numerator.as_expr(), RATIO, domain=QQ.frac_field(U))
        polynomial = polynomial.clear_denoms(convert=True)[1]
        # Only rational constants are divided out here. Parameter factors are retained.
        polynomial = sp.Poly(polynomial.as_expr(), RATIO, U, domain=QQ).clear_denoms()[1].primitive()[1]
        result.append(polynomial.as_expr())
    return result


def coprime_at_parameter_roots(parameter_polynomial, expression):
    """A rational expression is finite and nonzero at every root of H."""
    numerator, denominator = sp.fraction(sp.cancel(expression))
    records = []
    for part in (numerator, denominator):
        polynomial = sp.Poly(part, U, domain=QQ).clear_denoms()[1].primitive()[1]
        proof = modular_coprimality(parameter_polynomial, polynomial)
        require(proof is not None, "A required parameter function vanishes at an exceptional root")
        records.append({"coefficients": coefficient_strings(polynomial), "coprimality": proof})
    return {"numerator": records[0], "denominator": records[1]}


def modular_resultant_certificate(first_expression, second_expression, parameter_polynomial):
    prime = 101
    domain = GF(prime).poly_ring(U)
    first = sp.Poly(first_expression, RATIO, domain=domain)
    second = sp.Poly(second_expression, RATIO, domain=domain)
    require(first.degree() == sp.degree(first_expression, RATIO)
            and second.degree() == sp.degree(second_expression, RATIO), "Modular reduction lost a velocity degree")
    parameter_mod = sp.Poly(parameter_polynomial, U, modulus=prime)
    require(parameter_mod.degree() == parameter_polynomial.degree(), "Modular reduction lost the parameter degree")
    resultant = sp.Poly(first.resultant(second), U, modulus=prime)
    S, T, common = sp.gcdex(parameter_mod, resultant)
    require(common == sp.Poly(1, U, modulus=prime) and S * parameter_mod + T * resultant == common,
            "The parameter factor and higher derivative resultant are not coprime modulo the prime")
    return {"prime": prime, "velocity_degrees": [first.degree(), second.degree()],
            "resultant_degree": resultant.degree(),
            "resultant_coefficients": coefficient_strings(resultant),
            "S": coefficient_strings(S), "T": coefficient_strings(T),
            "identity": "S * parameter_factor + T * resultant = 1 modulo prime"}


def mixed_branch_functions(derivatives):
    K, u = field((U,), QQ)
    x, y = 1 - u**2, 2 * u
    ratio = -x**3 / y**3
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]

    def mapped(polynomial, shift=(0, 0, 0)):
        result = {}
        for (ib, ic, ip, iq), coefficient in polynomial.terms():
            powers = (ib + ic - shift[0], ip - shift[1], iq - shift[2])
            require(all(power >= 0 and power % 2 == 0 for power in powers), "Unexpected mixed mode power")
            powers = tuple(power // 2 for power in powers)
            result[powers] = result.get(powers, K.zero) + K.from_expr(coefficient) * ratio**ic
        return result

    equations = [mapped(polynomials[1]), mapped(polynomials[3]), mapped(polynomials[6], (1, 1, 1))]
    divisor, values = solve_field_linear(equations, [(1, 0, 0), (0, 1, 0), (0, 0, 1)], K)
    return divisor.as_expr(), [value.as_expr() for value in values]


def isolate_one_root(polynomial, lower, upper):
    scale = sp.ilcm(lower.q, upper.q)
    transformed = polynomial.transform(sp.Poly(scale * upper * U + scale * lower, U),
                                       sp.Poly(scale * U + scale, U))
    signs = [sp.sign(value) for value in transformed.all_coeffs() if value]
    variations = sum(first != second for first, second in zip(signs, signs[1:]))
    require(variations == 1 and polynomial.eval(lower) * polynomial.eval(upper) < 0,
            "The interval must contain exactly one real exceptional parameter")
    return {"interval": [str(lower), str(upper)], "mobius_sign_changes": 1,
            "endpoint_sign_change": True}


def resolve_branch(branch_name, zero_mode, base_certificate, mixed_functions):
    source = base_certificate["branches"][branch_name]
    other_name = "q_zero" if branch_name == "p_zero" else "p_zero"
    other = base_certificate["branches"][other_name]
    large = [factor for factor in source["resultant_factors"] if factor["degree"] == 347]
    require(len(large) == 1, "Expected exactly one large parameter factor")
    factor = large[0]
    H = sp.Poly.from_list([int(value) for value in factor["coefficients"]], U)
    derivatives = family_derivatives(10, zero_mode=zero_mode)
    print(f"PASS  {branch_name}: symbolic derivatives through order ten", flush=True)
    numerators = reduced_even_numerators(derivatives, zero_mode)
    higher = modular_resultant_certificate(*numerators, H)
    print(f"PASS  {branch_name}: sixth and tenth derivative resultant clears the large factor", flush=True)

    checks = {}
    for name, data in ((branch_name, source), (other_name, other)):
        functions = {"cramer_numerator": data["b_squared_numerator"]["expression"],
                     "zero_chart_determinant": data["b_zero_chart"]["determinant"]["expression"],
                     "zero_chart_sixth_remainder": data["b_zero_chart"]["sixth_remainder"]["expression"]}
        for index, item in enumerate(data["normalization_leading_coefficients"]):
            functions[f"normalization_{index}"] = item["expression"]
        checks[name] = {key: coprime_at_parameter_roots(H, sp.sympify(value)) for key, value in functions.items()}
    cross_checks = []
    for item in other["resultant_factors"]:
        polynomial = sp.Poly.from_list([int(value) for value in item["coefficients"]], U)
        proof = modular_coprimality(H, polynomial)
        require(proof is not None, "The two zero mode branches have a common exceptional parameter")
        cross_checks.append({"degree": item["degree"], "coprimality": proof})

    mixed_determinant, squared_modes = mixed_functions
    mixed = []
    for bounds in factor["isolated_roots_in_physical_parameter_domain"]:
        lower, upper = map(sp.Rational, bounds)
        midpoint = (lower + upper) / 2
        candidates = [("p_squared", squared_modes[1]), ("q_squared", squared_modes[2])]
        negative = [(name, value) for name, value in candidates if value.subs(U, midpoint) < 0]
        require(negative, "The mixed branch requires an additional even derivative check")
        name, value = negative[0]
        sign_proof = rational_sign_certificate(value, lower, upper)
        require(sign_proof["sign"] < 0, "The squared mode must remain negative throughout the root interval")
        mixed.append({**isolate_one_root(H, lower, upper), "negative_mode": name,
                      "negative_square": sign_proof,
                      "determinant": rational_sign_certificate(mixed_determinant, lower, upper)})
    mixed_zero = base_certificate["branches"]["linear_factor_zero"]["b_zero_chart"]
    mixed_zero_checks = {name: coprime_at_parameter_roots(H, sp.sympify(value["expression"]))
                         for name, value in mixed_zero.items()}
    print(f"PASS  {branch_name}: every other velocity branch and zero chart at all {len(mixed)} physical parameter roots", flush=True)
    return {"parameter_factor": coefficient_strings(H), "degree": H.degree(),
            "sixth_numerator": str(numerators[0]), "tenth_numerator": str(numerators[1]),
            "higher_resultant": higher, "nondegeneracy_checks": checks,
            "other_branch_resultant_checks": cross_checks,
            "mixed_branch_root_intervals": mixed, "mixed_zero_chart": mixed_zero_checks,
            "parameter_roots_excluded": len(mixed), "excluded_by_order": 10}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("rectangle_exception_certificate.json"))
    args = parser.parse_args()
    started = perf_counter()
    root = Path(__file__).resolve().parent
    base = json.loads((root / "rectangle_interval_certificate.json").read_text())
    mixed = mixed_branch_functions(family_derivatives())
    # These identities link the new derivation with the existing interval artifact.
    require(sp.cancel(mixed[0] - sp.sympify(base["branches"]["linear_factor_zero"]["b_nonzero_chart"]["determinant"]["expression"])) == 0,
            "Mixed determinant disagrees with the earlier calculation")
    require(sp.cancel(mixed[1][1] - sp.sympify(base["branches"]["linear_factor_zero"]["b_nonzero_chart"]["p_squared"]["expression"])) == 0,
            "Mixed squared mode disagrees with the earlier calculation")
    branches = {name: resolve_branch(name, mode, base, mixed)
                for name, mode in (("p_zero", P), ("q_zero", Q))}
    certificate = {
        "schema": 1,
        "scope": "Every real parameter root in (0,1) of either stored degree 347 resultant factor",
        "conclusion": "No centered real planar velocity makes all ten inertia derivatives vanish",
        "parameter_roots_excluded": sum(value["parameter_roots_excluded"] for value in branches.values()),
        "all_rectangles_proved": False, "branches": branches,
    }
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")


if __name__ == "__main__":
    main()
