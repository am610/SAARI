"""Symbolic rectangle derivatives and a continuous interval certificate.

The half sides are 1-u**2 and 2*u, with 0 < u < 1. Polynomial ring
arithmetic keeps the full velocity dependence exact and practical locally.
"""

import argparse
from itertools import combinations
import json
from math import factorial
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

from rectangle_family import B, C, P, Q, coefficient_strings
from rectangle_pilot import require


U = sp.Symbol("u")
RATIO = sp.Symbol("t")


def family_derivatives(order=8, zero_mode=None, geometry="rectangle"):
    """Expand the rectangle force over QQ(u)[b,c,p,q].

    Pair radii are explicitly 2x, 2y, or 2(1+u**2). They are positive
    throughout the stated physical domain. This avoids symbolic square
    root branch assumptions.
    """
    if order < 2 or order > 10:
        raise ValueError("Supported derivative orders run from two through ten")
    if zero_mode not in (None, P, Q):
        raise ValueError("A zero mode must be p or q")
    if geometry not in ("rectangle", "rhombus"):
        raise ValueError("Unknown symmetric geometry")
    K, u = field((U,), QQ)
    R, b, c, p, q = ring((B, C, P, Q), K.to_domain())
    if zero_mode == P:
        p = R.zero
    elif zero_mode == Q:
        q = R.zero
    x, y, diagonal = 1 - u**2, 2 * u, 1 + u**2
    points = ([(x, y), (-x, y), (-x, -y), (x, -y)] if geometry == "rectangle" else
              [(x, K.zero), (-x, K.zero), (K.zero, y), (K.zero, -y)])
    signs = (1, -1, 1, -1) if geometry == "rectangle" else (1, 1, -1, -1)
    jets = [[(R.ground_new(X), R.ground_new(Y)), (b * Y + p * sign, c * X + q * sign)]
            for (X, Y), sign in zip(points, signs)]
    pairs = {}
    for i, j in combinations(range(4), 2):
        radius = (2 * y if points[i][0] == points[j][0] else
                  2 * x if points[i][1] == points[j][1] else
                  (2 * diagonal if geometry == "rectangle" else diagonal))
        pairs[i, j] = ([], [], radius)
    for n in range(order - 1):
        acceleration = [[R.zero, R.zero] for _ in points]
        for (i, j), (squared_radius, inverse_cube, radius) in pairs.items():
            delta = [tuple(jets[i][k][axis] - jets[j][k][axis] for axis in range(2))
                     for k in range(n + 1)]
            squared_radius.append(sum((sum((delta[k][axis] * delta[n - k][axis]
                                           for axis in range(2)), R.zero)
                                       for k in range(n + 1)), R.zero))
            if n == 0:
                inverse_cube.append(R.ground_new(1 / radius**3))
            else:
                inverse_cube.append(sum(((-QQ(1, 2) * k - n) * squared_radius[k] * inverse_cube[n - k]
                                         for k in range(1, n + 1)), R.zero) / (n * squared_radius[0]))
            force = [sum((delta[k][axis] * inverse_cube[n - k] for k in range(n + 1)), R.zero)
                     for axis in range(2)]
            for axis in range(2):
                acceleration[i][axis] -= force[axis]
                acceleration[j][axis] += force[axis]
        for i in range(4):
            jets[i].append(tuple(value / ((n + 1) * (n + 2)) for value in acceleration[i]))
    derivatives = []
    for n in range(1, order + 1):
        value = factorial(n) * sum((sum((sum((body[k][axis] * body[n - k][axis]
                                               for axis in range(2)), R.zero)
                                         for k in range(n + 1)), R.zero) for body in jets), R.zero)
        derivatives.append(value.as_expr())
    return tuple(derivatives)


def polynomial_no_root_certificate(expression, lower, upper):
    """Use Descartes signs after a Mobius transformation of an interval.

    u = (upper*z + lower)/(z+1) maps z > 0 onto the open interval.
    Zero coefficient sign changes excludes roots. Endpoints are checked
    separately, so the certificate covers the closed interval as well.
    """
    polynomial = sp.Poly(expression, U, domain=QQ).clear_denoms()[1].primitive()[1]
    if polynomial.LC() < 0:
        polynomial = -polynomial
    scale = sp.ilcm(lower.q, upper.q)
    transformed = polynomial.transform(sp.Poly(scale * upper * U + scale * lower, U),
                                       sp.Poly(scale * U + scale, U))
    signs = [sp.sign(coefficient) for coefficient in transformed.all_coeffs() if coefficient]
    changes = sum(first != second for first, second in zip(signs, signs[1:]))
    require(changes == 0 and polynomial.eval(lower) != 0 and polynomial.eval(upper) != 0,
            f"The interval certificate did not exclude a parameter root of degree {polynomial.degree()}")
    return {"coefficients": coefficient_strings(polynomial), "degree": int(polynomial.degree()),
            "mobius_sign_changes": int(changes),
            "sign_at_midpoint": int(sp.sign(polynomial.eval((lower + upper) / 2)))}


def rational_sign_certificate(expression, lower, upper):
    numerator, denominator = sp.fraction(sp.cancel(expression))
    require(numerator != 0, "Expected a nonzero rational function")
    records = [polynomial_no_root_certificate(part, lower, upper) for part in (numerator, denominator)]
    return {"expression": str(sp.factor(expression)), "numerator": records[0], "denominator": records[1],
            "sign": int(sp.sign(expression.subs(U, (lower + upper) / 2)))}


def determinant(matrix, zero):
    if len(matrix) == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    return sum(((-1)**j * matrix[0][j] * determinant(
        [[matrix[i][k] for k in range(3) if k != j] for i in range(1, 3)], zero)
                for j in range(3)), zero)


def solve_field_linear(equations, monomials, K):
    matrix = [[equation.get(monomial, K.zero) for monomial in monomials] for equation in equations]
    rhs = [-equation.get((0, 0, 0), K.zero) for equation in equations]
    divisor = determinant(matrix, K.zero)
    require(divisor != 0, "The symbolic squared mode system is identically singular")
    values = []
    for column in range(len(monomials)):
        replaced = [[rhs[i] if j == column else matrix[i][j] for j in range(len(monomials))]
                    for i in range(len(monomials))]
        values.append(determinant(replaced, K.zero) / divisor)
    return divisor, values


def zero_chart(derivatives, zero_mode, K, lower, upper):
    """Handle b = 0 on a zero mode branch, without dividing by b."""
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]
    equations = []
    for polynomial in (polynomials[1], polynomials[3]):
        equations.append({
            (0, 1, 0): K.from_expr(polynomial.coeff_monomial(C**2)),
            (0, 0, 1): K.from_expr(polynomial.coeff_monomial(Q**2 if zero_mode == P else P**2)),
            (0, 0, 0): K.from_expr(polynomial.coeff_monomial(1)),
        })
    divisor, values = solve_field_linear(equations, [(0, 1, 0), (0, 0, 1)], K)
    remainder = K.zero
    for (ib, ic, ip, iq), coefficient in polynomials[5].terms():
        if ib or (ip if zero_mode == P else iq):
            continue
        mode_power = iq if zero_mode == P else ip
        require(ic % 2 == mode_power % 2 == 0, "Unexpected odd velocity power")
        remainder += K.from_expr(coefficient) * values[0]**(ic // 2) * values[1]**(mode_power // 2)
    return {"determinant": rational_sign_certificate(divisor.as_expr(), lower, upper),
            "sixth_remainder": rational_sign_certificate(remainder.as_expr(), lower, upper)}


def zero_mode_resultant(derivatives, zero_mode, lower, upper):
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
    require(numerator_x.degree() == 0, "The singular ratio denominator requires a different chart")
    polynomials_t = []
    normalizations = []
    for derivative_index, total_degree in ((5, 2), (7, 3)):
        numerator = R.zero
        for (ib, ic, ip, iq), coefficient in polynomials[derivative_index].terms():
            if ip if zero_mode == P else iq:
                continue
            mode_power = iq if zero_mode == P else ip
            require((ib + ic) % 2 == mode_power % 2 == 0, "Unexpected odd velocity power")
            k, j = (ib + ic) // 2, mode_power // 2
            numerator += (K.from_expr(coefficient) * t**ic * numerator_x**k * numerator_w**j
                          * divisor**(total_degree - k - j))
        polynomial = sp.Poly(numerator.as_expr(), RATIO, domain=QQ.frac_field(U))
        normalizations.append(rational_sign_certificate(polynomial.LC(), lower, upper))
        polynomial = polynomial.monic()
        polynomial = polynomial.clear_denoms(convert=True)[1]
        polynomials_t.append(polynomial.as_expr())
    resultant = sp.resultant(*polynomials_t, RATIO)
    require(resultant != 0, "The symbolic even derivative numerators share a factor")
    unit, factors = sp.factor_list(resultant, U)
    factor_records = []
    for factor, multiplicity in factors:
        record = polynomial_no_root_certificate(factor, lower, upper)
        record["multiplicity"] = int(multiplicity)
        intervals = sp.polys.polytools.intervals(sp.Poly(factor, U), inf=0, sup=1,
                                                eps=sp.Rational(1, 10**8), sqf=True)
        record["isolated_roots_in_physical_parameter_domain"] = [
            [str(left), str(right)] for left, right in intervals if 0 < left <= right < 1
        ]
        factor_records.append(record)
    return {
        "sixth_numerator": str(polynomials_t[0]), "eighth_numerator": str(polynomials_t[1]),
        "b_squared_numerator": rational_sign_certificate(numerator_x.as_expr(), lower, upper),
        "b_squared": str(sp.cancel(numerator_x.as_expr() / divisor.as_expr())),
        "other_mode_squared": str(sp.cancel(numerator_w.as_expr() / divisor.as_expr())),
        "normalization_leading_coefficients": normalizations,
        "resultant_degree": int(sp.degree(resultant, U)),
        "resultant_unit": str(unit), "resultant_factors": factor_records,
        "b_zero_chart": zero_chart(derivatives, zero_mode, K, lower, upper),
    }


def mixed_mode_interval(derivatives, lower, upper):
    K, u = field((U,), QQ)
    x, y = 1 - u**2, 2 * u
    ratio = -x**3 / y**3
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]

    def mapped(polynomial, shift=(0, 0, 0)):
        result = {}
        for (ib, ic, ip, iq), coefficient in polynomial.terms():
            powers = (ib + ic - shift[0], ip - shift[1], iq - shift[2])
            require(all(power >= 0 and power % 2 == 0 for power in powers),
                    "Unexpected velocity factor in the mixed branch")
            powers = tuple(power // 2 for power in powers)
            result[powers] = result.get(powers, K.zero) + K.from_expr(coefficient) * ratio**ic
        return result

    equations = [mapped(polynomials[1]), mapped(polynomials[3]), mapped(polynomials[6], (1, 1, 1))]
    divisor, values = solve_field_linear(equations, [(1, 0, 0), (0, 1, 0), (0, 0, 1)], K)
    negative_mode = rational_sign_certificate(values[1].as_expr(), lower, upper)
    require(negative_mode["sign"] < 0, "The mixed branch was not excluded by a negative squared mode")
    zero_equations = [{monomial: value for monomial, value in equation.items() if monomial[0] == 0}
                      for equation in equations[:2]]
    zero_divisor, zero_values = solve_field_linear(zero_equations, [(0, 1, 0), (0, 0, 1)], K)
    remainder = K.zero
    for (ib, ip, iq), coefficient in mapped(polynomials[5]).items():
        if ib == 0:
            remainder += coefficient * zero_values[0]**ip * zero_values[1]**iq
    return {
        "ratio": str(ratio.as_expr()),
        "b_nonzero_chart": {"determinant": rational_sign_certificate(divisor.as_expr(), lower, upper),
                            "p_squared": negative_mode},
        "b_zero_chart": {"determinant": rational_sign_certificate(zero_divisor.as_expr(), lower, upper),
                         "sixth_remainder": rational_sign_certificate(remainder.as_expr(), lower, upper)},
    }


def interval_certificate(derivatives, lower=sp.Rational(49, 100), upper=sp.Rational(51, 100)):
    require(0 < lower < upper < 1, "The parameter interval must lie inside (0,1)")
    square = sp.Poly(U**2 + 2 * U - 1, U)
    require(square.count_roots(lower, upper) == 0, "The interval must exclude the square")
    expected_fifth = 36 * P * Q * (B / (2 * U)**3 + C / (1 - U**2)**3)
    require(sp.cancel(derivatives[4] - expected_fifth) == 0, "General fifth derivative identity failed")
    branches = {}
    for mode in (P, Q):
        branches[str(mode) + "_zero"] = zero_mode_resultant(derivatives, mode, lower, upper)
        print(f"PASS  Symbolic branch {mode} = 0 on the entire closed interval", flush=True)
    branches["linear_factor_zero"] = mixed_mode_interval(derivatives, lower, upper)
    print("PASS  Symbolic mixed branch and every zero velocity chart", flush=True)
    ratio_bounds = [(1 - value**2) / (2 * value) for value in (upper, lower)]
    return {
        "schema": 1,
        "scope": "Four identical positive masses, arbitrary centered planar velocities",
        "parameter": "Half sides 1-u**2 and 2*u, up to similarity",
        "closed_parameter_interval": [str(lower), str(upper)],
        "closed_short_to_long_side_interval": [str(value) for value in ratio_bounds],
        "conclusion": "No centered real velocity makes inertia derivatives one through eight all vanish",
        "all_rectangles_proved": False,
        "branches": branches,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("rectangle_interval_certificate.json"))
    args = parser.parse_args()
    started = perf_counter()
    derivatives = family_derivatives()
    print("PASS  Symbolic derivatives through order eight computed", flush=True)
    certificate = interval_certificate(derivatives)
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")


if __name__ == "__main__":
    main()
