"""Exact exclusion at the equal mass rectangle with sides 6 and 8.

All six centered velocity components are retained before linear reduction.
Sturm root counts and polynomial coprimality finish the branch analysis.
"""

import argparse
import json
from pathlib import Path
from time import perf_counter

import sympy as sp

from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import (
    inertia_derivatives_from_taylor,
    position_taylor_coefficients,
    potential_coefficients,
)


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def positive_quadratic(expression, variable):
    polynomial = sp.Poly(expression, variable, domain=sp.QQ)
    require(polynomial.degree() == 2 and polynomial.LC() > 0
            and sp.discriminant(polynomial) < 0, "Expected a strictly positive quadratic")


def primitive_numerator(expression, variable):
    numerator = sp.fraction(sp.cancel(expression))[0]
    polynomial = sp.Poly(numerator, variable, domain=sp.QQ).clear_denoms()[1].primitive()[1]
    return polynomial if polynomial.LC() > 0 else -polynomial


def polynomial_record(polynomial):
    return [int(value) for value in polynomial.all_coeffs()]


def verify_potential_identity(masses, coefficients, derivatives):
    potential = potential_coefficients(masses, coefficients, len(derivatives) - 2)
    for n in range(3, len(derivatives) + 1):
        check_zero(derivatives[n - 1] - 2 * sp.factorial(n - 2) * potential[n - 2],
                   f"Potential identity at derivative {n}")


def reduce_branch(derivatives, zero_variable, other, b, c, t):
    """Solve I'' = I^(4) = 0 for b**2 and the remaining squared mode."""
    X, W = sp.symbols("X W", real=True)
    squared = []
    for derivative in derivatives:
        polynomial = sp.Poly(sp.expand(derivative.subs({zero_variable: 0, c: t * b})), b, other)
        require(all(i % 2 == j % 2 == 0 for i, j in polynomial.monoms()),
                "Unexpected odd power in a branch")
        squared.append(sum(coefficient * X**(i // 2) * W**(j // 2)
                           for (i, j), coefficient in polynomial.terms()))
    solutions = sp.solve([squared[1], squared[3]], (X, W), dict=True)
    require(len(solutions) == 1, "Expected a unique solution for the squared modes")
    solution = {key: sp.factor(value) for key, value in solutions[0].items()}
    reduced = [sp.factor(value.subs(solution)) for value in squared]
    for value in reduced[:5]:
        check_zero(value, "Branch constraints through order five")
    return solution[X], solution[W], reduced


def rectangle_checks():
    a, b, c, d, p, q = sp.symbols("a b c d p q", real=True)
    t = sp.Symbol("t", real=True)
    positions = [sp.Matrix(point) for point in [(3, 4), (-3, 4), (-3, -4), (3, -4)]]
    velocities = [sp.Matrix([a * x + b * y + p * x * y / 12,
                             c * x + d * y + q * x * y / 12]) for x, y in positions]
    derivatives, _ = inertia_derivatives([1] * 4, positions, velocities)
    check_zero(derivatives[0] - 8 * (9 * a + 16 * d), "Rectangle first derivative")
    check_zero(derivatives[2] + (608 * a + 567 * d) / 750, "Rectangle third derivative")
    linear = sp.solve([derivatives[0], derivatives[2]], (a, d))
    require(linear == {a: 0, d: 0}, "Linear constraints must force a = d = 0")
    velocities = [velocity.subs(linear) for velocity in velocities]
    coefficients = position_taylor_coefficients([1] * 4, positions, velocities, 6)
    jet_derivatives = inertia_derivatives_from_taylor([1] * 4, coefficients)
    for direct, jet in zip(derivatives, jet_derivatives):
        check_zero(direct.subs(linear) - jet, "Independent Taylor and pair formulas")
    verify_potential_identity([1] * 4, coefficients, jet_derivatives)
    check_zero(jet_derivatives[4] - p * q * (27 * b + 64 * c) / 48,
               "Fifth derivative factorization")
    print("PASS  All six centered velocities: linear constraints and independent Taylor checks.")

    N2 = sp.expand(30 * jet_derivatives[1])
    N4 = sp.expand(129600000 * jet_derivatives[3])
    # If b = 0, this positive combination contradicts N2 = N4 = 0.
    at_zero = sp.Poly((N4 + sp.Rational(160256, 5) * N2).subs(b, 0), c, p, q)
    require(at_zero.monoms() == [(0, 2, 0), (0, 0, 2), (0, 0, 0)]
            and all(value > 0 for value in at_zero.coeffs()), "Failed to exclude b = 0")
    B = 3840 + 2160 * t**2
    C = sp.expand(N4.subs({c: t * b, p: 0, q: 0})).coeff(b, 2)
    combination = sp.Poly(sp.expand((B * N4.subs(c, t * b)
                                   - C * N2.subs(c, t * b)) / 48), p, q)
    G = combination.coeff_monomial(1)
    Dp = combination.coeff_monomial(p**2)
    Dq = combination.coeff_monomial(q**2)
    check_zero(combination.as_expr() - G - Dp * p**2 - Dq * q**2,
               "Feasible ratio identity")
    positive_quadratic(Dp, t)
    positive_quadratic(Dq, t)
    lower, upper = -sp.Rational(23, 5), -sp.Rational(759, 500)
    Gpoly = sp.Poly(G, t)
    require(Gpoly.LC() > 0 and Gpoly.eval(lower) > 0 and Gpoly.eval(upper) > 0
            and Gpoly.eval(-3) < 0 and Gpoly.count_roots(lower, upper) == 2,
            "Failed to bound every feasible velocity ratio")
    require(Gpoly.eval(-sp.Rational(27, 64)) > 0,
            "Failed to exclude the third fifth derivative branch")
    print("PASS  Every feasible ratio lies in the certified interval; fifth derivative leaves p = 0 or q = 0.")

    bx_p, w_p, reduced_p = reduce_branch(jet_derivatives, p, q, b, c, t)
    positive_quadratic(sp.denom(bx_p), t)
    positive_quadratic(sp.denom(w_p), t)
    Fp = primitive_numerator(reduced_p[5], t)
    require(Fp.count_roots(lower, upper) == 0, "A p = 0 candidate survives order six")
    print("PASS  Branch p = 0: exact Sturm count excludes every candidate at order six.")

    coefficients_q = position_taylor_coefficients(
        [1] * 4, positions, [velocity.subs(q, 0) for velocity in velocities], 8)
    derivatives_q = inertia_derivatives_from_taylor([1] * 4, coefficients_q)
    for short, long in zip(jet_derivatives, derivatives_q):
        check_zero(short.subs(q, 0) - long, "Consistent Taylor truncation")
    verify_potential_identity([1] * 4, coefficients_q, derivatives_q)
    bx_q, w_q, reduced_q = reduce_branch(derivatives_q, q, p, b, c, t)
    positive_quadratic(sp.denom(bx_q), t)
    positive_quadratic(sp.denom(w_q), t)
    check_zero(reduced_q[6], "Seventh derivative on q = 0")
    Fq = primitive_numerator(reduced_q[5], t)
    Jq = primitive_numerator(reduced_q[7], t)
    require(sp.gcd(Fq, Jq).degree() == 0, "Sixth and eighth numerators share a root")

    # A compact second certificate of coprimality, using arithmetic modulo 101.
    prime = 101
    fmod = sp.Poly(Fq, modulus=prime)
    jmod = sp.Poly(Jq, modulus=prime)
    require(fmod.degree() == Fq.degree() and jmod.degree() == Jq.degree(),
            "Reduction modulo the prime must preserve degrees")
    S, T, gcd = sp.gcdex(fmod, jmod)
    require(gcd == sp.Poly(1, t, modulus=prime)
            and (S * fmod + T * jmod) == gcd, "Invalid modular Bezout certificate")
    require(Fq.count_roots(lower, upper) == 2, "Expected two surviving ratios at order six")
    survivors = []
    for (left, right), multiplicity in Fq.intervals(eps=sp.Rational(1, 100000)):
        if lower < left <= right < upper:
            require(Gpoly.eval(left) < 0 and Gpoly.eval(right) < 0 and multiplicity == 1,
                    "A surviving ratio must give positive squared velocity modes")
            survivors.append([str(left), str(right)])
    require(len(survivors) == 2, "Expected two isolated feasible ratios")
    print("PASS  Branch q = 0: two ratios survive order seven; coprimality excludes both at order eight.")

    witness = {b: sp.sqrt(bx_q.subs(t, -3)), c: -3 * sp.sqrt(bx_q.subs(t, -3)),
               p: sp.sqrt(w_q.subs(t, -3)), q: 0}
    for value in jet_derivatives[:5]:
        check_zero(value.subs(witness), "Changing shape witness through order five")
    sixth_witness = sp.factor(jet_derivatives[5].subs(witness))
    require(sixth_witness > 0, "The witness must fail the sixth derivative")
    # The first horizontal edge has r_12' = 2p, so this is a changing shape.
    require(witness[p] > 0, "The witness must change a mutual distance")
    print("PASS  Explicit changing shape control: first five derivatives vanish, sixth is positive.")
    print("RESULT  No centered planar velocity at the 6 by 8 rectangle passes all eight derivatives.")

    return {
        "schema": 1,
        "scope": "Four unit masses at (3,4), (-3,4), (-3,-4), (3,-4), with G = 1",
        "conclusion": "No centered real velocity makes inertia derivatives one through eight all vanish",
        "coefficient_order": "Descending powers of t = c/b",
        "feasible_ratio_polynomial": polynomial_record(Gpoly),
        "feasible_ratio_outer_interval": [str(lower), str(upper)],
        "positive_mode_coefficients": {
            "p_squared": polynomial_record(sp.Poly(Dp, t)),
            "q_squared": polynomial_record(sp.Poly(Dq, t)),
        },
        "branch_p_zero": {
            "b_squared": str(bx_p), "q_squared": str(w_p),
            "sixth_primitive_numerator": polynomial_record(Fp),
            "sixth_roots_in_outer_interval": 0,
        },
        "branch_q_zero": {
            "b_squared": str(bx_q), "p_squared": str(w_q),
            "sixth_primitive_numerator": polynomial_record(Fq),
            "eighth_primitive_numerator": polynomial_record(Jq),
            "ratios_surviving_order_seven": survivors,
            "rational_polynomial_gcd": 1,
            "bezout_mod_prime": {
                "prime": prime, "S": polynomial_record(S), "T": polynomial_record(T),
                "identity": "S * sixth + T * eighth = 1 modulo prime",
            },
        },
        "changing_shape_control": {
            "ratio": -3, "b_squared": str(bx_q.subs(t, -3)),
            "p_squared": str(w_q.subs(t, -3)), "q": 0,
            "passes_through_order": 5, "sixth_derivative": str(sixth_witness),
            "first_horizontal_distance_derivative": "2p > 0",
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, help="Write the verified algebraic certificate as JSON")
    args = parser.parse_args()
    start = perf_counter()
    certificate = rectangle_checks()
    if args.certificate:
        args.certificate.write_text(json.dumps(certificate, indent=2) + "\n")
        print(f"Saved certificate to {args.certificate}")
    print(f"Elapsed: {perf_counter() - start:.2f} seconds")


if __name__ == "__main__":
    main()
