"""Exclude complex centered velocities at every nonsquare equal mass rectangle.

The square is handled by square_pilot.py. This program retains all parameter
factors, treats singular linear systems before division, and uses a fixed
pseudodivision bound in the critical parameter calculation.
"""

import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import GF, QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

from rectangle_exceptions import (
    mixed_branch_functions, modular_resultant_certificate, reduced_even_numerators,
)
from rectangle_family import B, C, P, Q, coefficient_strings, modular_coprimality
from rectangle_pilot import require
from rectangle_symbolic import RATIO, U, family_derivatives, solve_field_linear


SQUARE = sp.Poly(U**2 + 2 * U - 1, U)
BASE_DENOMINATORS = sp.Poly(U * (U - 1) * (U + 1) * (U**2 + 1), U)


def integer_polynomial(expression, *variables):
    return sp.Poly(expression, *variables, domain=QQ).clear_denoms()[1].primitive()[1]


def parameter_parts(expression):
    numerator, denominator = sp.fraction(sp.cancel(expression))
    return integer_polynomial(numerator, U), integer_polynomial(denominator, U)


def denominator_check(expression, extra=None):
    _, denominator = parameter_parts(expression)
    allowed = BASE_DENOMINATORS if extra is None else BASE_DENOMINATORS * extra
    require(allowed.rem(denominator.sqf_part()).is_zero,
            "A rational identity has an untracked denominator factor")


def physical_factor_record(polynomial, special=()):
    """Classify every factor as a named case, the square, or no physical root."""
    polynomial = sp.Poly(polynomial, U, domain=QQ)
    require(not polynomial.is_zero, "An identically zero parameter polynomial cannot exclude a branch")
    for name, known in (("square", SQUARE), *special):
        if polynomial.monic() == known.monic():
            return [{"coefficients": coefficient_strings(integer_polynomial(polynomial.as_expr(), U)),
                     "multiplicity": 1, "category": name}]
    records = []
    for factor, multiplicity in sp.factor_list(polynomial.as_expr(), U)[1]:
        part = integer_polynomial(factor, U)
        category = None
        if part.monic() == SQUARE.monic():
            category = "square"
        for name, known in special:
            if part.monic() == known.monic():
                category = name
        if category is None:
            transformed = part.transform(sp.Poly(U, U), sp.Poly(U + 1, U))
            signs = [sp.sign(value) for value in transformed.all_coeffs() if value]
            changes = sum(first != second for first, second in zip(signs, signs[1:]))
            require(changes == 0, "An unclassified parameter factor has a possible root in (0,1)")
            category = "no_root_in_open_physical_domain"
        records.append({"coefficients": coefficient_strings(part), "multiplicity": int(multiplicity),
                        "category": category})
    return records


def linear_and_remainder_certificate(divisor, cramer_numerator, remainders):
    determinant_numerator, _ = parameter_parts(divisor)
    cramer, _ = parameter_parts(cramer_numerator)
    denominator_check(divisor)
    denominator_check(cramer_numerator)
    compatibility = sp.gcd(determinant_numerator, cramer)
    singular_cases = physical_factor_record(compatibility)
    numerators = []
    for remainder in remainders:
        denominator_check(remainder, determinant_numerator)
        numerators.append(parameter_parts(remainder)[0])
    common = sp.gcd(*numerators)
    common_cases = physical_factor_record(common)
    return {
        "determinant": str(divisor), "cramer_numerator": str(cramer_numerator),
        "singular_compatibility_gcd": coefficient_strings(compatibility),
        "singular_compatibility_factors": singular_cases,
        "sixth_remainder": str(remainders[0]), "eighth_remainder": str(remainders[1]),
        "remainder_gcd": coefficient_strings(common), "remainder_gcd_factors": common_cases,
    }


def mixed_global(derivatives):
    K, u = field((U,), QQ)
    divisor_expression, modes = mixed_branch_functions(derivatives)
    divisor = K.from_expr(divisor_expression)
    values = [K.from_expr(value) for value in modes]
    ratio = -(1 - u**2)**3 / (2 * u)**3
    remainders = []
    for order in (6, 8):
        value = K.zero
        for (ib, ic, ip, iq), coefficient in sp.Poly(derivatives[order - 1], B, C, P, Q).terms():
            require((ib + ic) % 2 == ip % 2 == iq % 2 == 0, "Unexpected mixed branch power")
            value += (K.from_expr(coefficient) * ratio**ic * values[0]**((ib + ic) // 2)
                      * values[1]**(ip // 2) * values[2]**(iq // 2))
        remainders.append(value.as_expr())
    return linear_and_remainder_certificate(divisor.as_expr(), (divisor * values[0]).as_expr(), remainders)


def zero_velocity_chart(derivatives, variables):
    K, u = field((U,), QQ)
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]
    equations = []
    for polynomial in (polynomials[1], polynomials[3]):
        equations.append({(0, 1, 0): K.from_expr(polynomial.coeff_monomial(variables[0]**2)),
                          (0, 0, 1): K.from_expr(polynomial.coeff_monomial(variables[1]**2)),
                          (0, 0, 0): K.from_expr(polynomial.coeff_monomial(1))})
    divisor, values = solve_field_linear(equations, [(0, 1, 0), (0, 0, 1)], K)
    remainders = []
    for order in (6, 8):
        value = K.zero
        for monomial, coefficient in polynomials[order - 1].terms():
            powers = dict(zip((B, C, P, Q), monomial))
            if any(power for variable, power in powers.items() if variable not in variables):
                continue
            first, second = [powers[variable] for variable in variables]
            require(first % 2 == second % 2 == 0, "Unexpected zero chart power")
            value += K.from_expr(coefficient) * values[0]**(first // 2) * values[1]**(second // 2)
        remainders.append(value.as_expr())
    return linear_and_remainder_certificate(divisor.as_expr(), (divisor * values[0]).as_expr(), remainders)


def fixed_pseudo_remainder(polynomial, divisor, bound):
    """Use a fixed operation sequence so specialization commutes exactly."""
    variable = divisor.gens[0]
    degree = divisor.degree()
    require(polynomial.degree() <= bound, "The pseudodivision bound is insufficient")
    result = polynomial
    for power in range(bound, degree - 1, -1):
        term = sp.Poly(result.nth(power) * variable**(power - degree), variable, domain=divisor.domain)
        result = result.mul_ground(divisor.LC()) - term * divisor
    require(result.degree() < degree, "Pseudodivision did not reduce the velocity degree")
    return result


def critical_parameter_certificate(derivatives, zero_mode, parameter_factor):
    K, u = field((U,), QQ)
    Xsym = sp.Symbol("X")
    R, t, X = ring((RATIO, Xsym), K.to_domain())
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]
    rows = []
    for polynomial in (polynomials[1], polynomials[3]):
        rows.append((K.from_expr(polynomial.coeff_monomial(B**2))
                     + K.from_expr(polynomial.coeff_monomial(B * C)) * t
                     + K.from_expr(polynomial.coeff_monomial(C**2)) * t**2,
                     R.ground_new(K.from_expr(polynomial.coeff_monomial(Q**2 if zero_mode == P else P**2))),
                     R.ground_new(K.from_expr(polynomial.coeff_monomial(1)))))
    (a, b, e), (c, d, f) = rows
    require(b.as_expr() == 8, "The energy equation must have a constant nonzero mode coefficient")
    determinant, numerator_x = a * d - b * c, -e * d + b * f
    nx, _ = parameter_parts(numerator_x.as_expr())
    require(nx.rem(parameter_factor).is_zero, "The critical parameter factor does not force Cramer's numerator to zero")
    W = (-e - a * X) / b
    even = []
    for order in (6, 8):
        value = R.zero
        for (ib, ic, ip, iq), coefficient in polynomials[order - 1].terms():
            if (ip if zero_mode == P else iq):
                continue
            other = iq if zero_mode == P else ip
            require((ib + ic) % 2 == other % 2 == 0, "Unexpected critical branch power")
            value += K.from_expr(coefficient) * t**ic * X**((ib + ic) // 2) * W**(other // 2)
        polynomial = sp.Poly(value.as_expr(), Xsym, RATIO, domain=QQ.frac_field(U))
        for coefficient in polynomial.coeffs():
            denominator_check(coefficient)
        even.append(integer_polynomial(polynomial.clear_denoms(convert=True)[1].as_expr(), Xsym, RATIO, U).as_expr())
    determinant_poly = sp.Poly(determinant.as_expr(), RATIO, domain=QQ.frac_field(U))
    for coefficient in determinant_poly.coeffs():
        denominator_check(coefficient)
    determinant_expression = integer_polynomial(
        determinant_poly.clear_denoms(convert=True)[1].as_expr(), RATIO, U).as_expr()
    leading = sp.Poly(determinant_expression, RATIO).LC()
    leading_proof = modular_coprimality(parameter_factor, sp.Poly(leading, U))
    require(leading_proof is not None, "The critical quadratic loses degree at a parameter root")
    prime = 101
    domain_x = GF(prime).poly_ring(U, RATIO)
    require([sp.degree(value, Xsym) for value in even] == [2, 3]
            and sp.degree(even[0], RATIO) <= 4 and sp.degree(even[1], RATIO) <= 6,
            "The generic critical degrees do not support the elimination bound")
    first, second = [sp.Poly(value, Xsym, domain=domain_x) for value in even]
    require(first.degree() == 2 and second.degree() == 3, "The critical even derivative degrees changed")
    resultant_x = first.resultant(second)
    domain_t = GF(prime).poly_ring(U)
    divisor_mod = sp.Poly(determinant_expression, RATIO, domain=domain_t)
    require(sp.degree(determinant_expression, RATIO) == divisor_mod.degree() == 2,
            "The ratio quadratic lost degree modulo the prime")
    resultant_t = sp.Poly(resultant_x, RATIO, domain=domain_t)
    # Three coefficients of degree at most four and two of degree at most
    # six bound the resultant degree in t by 3*4 + 2*6 = 24.
    bound = 24
    remainder = fixed_pseudo_remainder(resultant_t, divisor_mod, bound)
    A, BB, CC = divisor_mod.nth(2), divisor_mod.nth(1), divisor_mod.nth(0)
    L, M = remainder.nth(1), remainder.nth(0)
    necessary = sp.Poly(CC * L**2 - BB * L * M + A * M**2, U, modulus=prime)
    hmod = sp.Poly(parameter_factor, U, modulus=prime)
    require(hmod.degree() == parameter_factor.degree(), "The parameter degree changed modulo the prime")
    S, T, common = sp.gcdex(hmod, necessary)
    require(common == sp.Poly(1, U, modulus=prime) and S * hmod + T * necessary == common,
            "The critical parameter elimination did not exclude every candidate")
    return {"parameter_factor": coefficient_strings(parameter_factor),
            "sixth_numerator": str(even[0]), "eighth_numerator": str(even[1]),
            "ratio_quadratic": str(determinant_expression), "leading_coefficient_coprimality": leading_proof,
            "prime": prime, "fixed_pseudodivision_bound": bound,
            "necessary_polynomial": coefficient_strings(necessary),
            "S": coefficient_strings(S), "T": coefficient_strings(T),
            "identity": "S * parameter_factor + T * necessary_polynomial = 1 modulo prime"}


def zero_mode_global(zero_mode, interval_source, recompute_resultants=False):
    name = "p_zero" if zero_mode == P else "q_zero"
    source = interval_source["branches"][name]
    critical_record = next(item for item in source["resultant_factors"] if item["degree"] == 12)
    large_record = next(item for item in source["resultant_factors"] if item["degree"] == 347)
    critical = sp.Poly.from_list([int(value) for value in critical_record["coefficients"]], U)
    large = sp.Poly.from_list([int(value) for value in large_record["coefficients"]], U)
    derivatives = family_derivatives(10, zero_mode=zero_mode)
    raw6, raw8, raw10 = reduced_even_numerators(derivatives, zero_mode, orders=(6, 8, 10))
    print(f"PASS  {name}: raw sixth, eighth, and tenth derivative numerators", flush=True)
    scalars = []
    old = [sp.sympify(source[key]) for key in ("sixth_numerator", "eighth_numerator")]
    for raw, normalized in zip((raw6, raw8), old):
        first = sp.Poly(raw, RATIO, domain=QQ.frac_field(U))
        second = sp.Poly(normalized, RATIO, domain=QQ.frac_field(U))
        quotient, remainder = first.div(second)
        require(remainder.is_zero and quotient.degree() == 0 and quotient.as_expr().is_Rational,
                "A normalization introduced an additional parameter factor")
        scalars.append(str(quotient.as_expr()))
    # rectangle_symbolic.py already computes and factors these resultants
    # exactly. The constant normalization checks above link its polynomial
    # definitions with this independent raw construction. A full repeat is
    # available when rechecking that dependency is desired.
    if recompute_resultants:
        resultant = sp.Poly(sp.resultant(*old, RATIO), U)
        product = sp.prod(sp.Poly.from_list([int(value) for value in item["coefficients"]], U).as_expr()
                          ** item["multiplicity"] for item in source["resultant_factors"])
        quotient, remainder = resultant.div(sp.Poly(product, U))
        require(remainder.is_zero and quotient.degree() == 0, "Stored factors do not reproduce the resultant")
    factors = []
    for item in source["resultant_factors"]:
        polynomial = sp.Poly.from_list([int(value) for value in item["coefficients"]], U)
        classified = physical_factor_record(polynomial, (("critical_degree_12", critical), ("large_degree_347", large)))
        for factor in classified:
            factor["multiplicity"] *= item["multiplicity"]
        factors.extend(classified)
    nx, _ = parameter_parts(sp.sympify(source["b_squared_numerator"]["expression"]))
    nx_factors = physical_factor_record(nx, (("critical_degree_12", critical),))
    higher = modular_resultant_certificate(raw6, raw10, large)
    print(f"PASS  {name}: all resultant factors classified, degree 347 factor excluded at order ten", flush=True)
    special = critical_parameter_certificate(derivatives, zero_mode, critical)
    print(f"PASS  {name}: degree 12 factor excluded directly without dividing by Cramer's numerator", flush=True)
    chart = zero_velocity_chart(derivatives, (C, Q if zero_mode == P else P))
    return {"normalization_scalars": scalars, "resultant_factorization": factors,
            "cramer_numerator_factors": nx_factors,
            "large_factor_tenth_derivative": higher, "critical_factor": special,
            "b_zero_chart": chart}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("rectangle_global_certificate.json"))
    parser.add_argument("--recompute-base-resultants", action="store_true",
                        help="Repeat the exact base resultants already verified by rectangle_symbolic.py")
    args = parser.parse_args()
    started = perf_counter()
    input_path = Path(__file__).resolve().parent / "rectangle_interval_certificate.json"
    source = json.loads(input_path.read_text())
    derivatives = family_derivatives()
    mixed = mixed_global(derivatives)
    mixed_zero = zero_velocity_chart(derivatives, (P, Q))
    print("PASS  Mixed branch and its singular and zero velocity cases for every nonsquare rectangle", flush=True)
    branches = {name: zero_mode_global(mode, source, args.recompute_base_resultants)
                for name, mode in (("p_zero", P), ("q_zero", Q))}
    certificate = {
        "schema": 1,
        "scope": "Four identical positive masses, every real nonsquare rectangle, all centered complex planar velocities",
        "parameter_domain": "0 < u < 1, with u**2 + 2*u - 1 != 0",
        "conclusion": "No centered complex velocity makes all ten bilinear inertia derivatives vanish",
        "rectangle_family_exclusion_complete": True,
        "general_four_body_conjecture_proved": False,
        "base_certificate": {"path": input_path.name,
                             "sha256": hashlib.sha256(input_path.read_bytes()).hexdigest(),
                             "verified_by": "rectangle_symbolic.py exact resultant construction and factorization"},
        "square": "The separate square benchmark forces rigid rotation at the circular speed",
        "mixed_branch": mixed, "mixed_b_zero_chart": mixed_zero, "zero_mode_branches": branches,
    }
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")


if __name__ == "__main__":
    main()
