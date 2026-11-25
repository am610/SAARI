"""Exact velocity branch analysis for rational rectangles with unit masses.

The square uses the separate square benchmark. Every nonsquare calculation
starts with all six centered velocity components. Unresolved candidates are
reported explicitly, and required nondegeneracy checks stop on failure.
"""

import argparse
import json
from math import gcd
from pathlib import Path
from time import perf_counter

import sympy as sp

from rectangle_pilot import primitive_numerator, reduce_branch, require, verify_potential_identity
from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


B, C, P, Q = sp.symbols("b c p q", real=True)
T = sp.Symbol("t", real=True)


def squared_polynomial(expression, variables, squares):
    polynomial = sp.Poly(sp.expand(expression), *variables)
    require(all(all(exponent % 2 == 0 for exponent in monomial)
                for monomial in polynomial.monoms()), "Expected even velocity powers")
    return sum(coefficient * sp.prod(square**(exponent // 2)
                                    for square, exponent in zip(squares, monomial))
               for monomial, coefficient in polynomial.terms())


def coefficient_strings(polynomial):
    """Strings preserve exact integers in JSON readers with limited precision."""
    return [str(value) for value in polynomial.all_coeffs()]


def modular_coprimality(first, second):
    if sp.gcd(first, second).degree() != 0:
        return None
    variable = first.gens[0]
    for prime in sp.primerange(101, 1000):
        f = sp.Poly(first, modulus=prime)
        g = sp.Poly(second, modulus=prime)
        if f.degree() != first.degree() or g.degree() != second.degree():
            continue
        S, U, common = sp.gcdex(f, g)
        if common != sp.Poly(1, variable, modulus=prime):
            continue
        require(S * f + U * g == common, "Invalid modular coprimality certificate")
        return {"prime": int(prime), "S": coefficient_strings(S), "T": coefficient_strings(U)}
    return {"rational_gcd": "1", "modular_certificate": "No suitable prime below 1000"}


def sign_at_root(root_polynomial, interval, expression):
    """Certify the sign of a polynomial at one isolated real algebraic root."""
    polynomial = sp.Poly(expression, root_polynomial.gens[0], domain=sp.QQ)
    left, right = interval
    if polynomial.is_zero:
        return 0
    if left == right:
        return int(sp.sign(polynomial.eval(left)))
    common = sp.gcd(root_polynomial, polynomial)
    if common.degree() > 0 and common.count_roots(left, right):
        return 0
    while polynomial.count_roots(left, right):
        left, right = root_polynomial.refine_root(left, right, steps=4)
    return int(sp.sign(polynomial.eval((left + right) / 2)))


def feasible_roots(polynomial, b_squared, mode_squared):
    """Count admissible isolated roots, or return None for a zero polynomial."""
    if polynomial.is_zero:
        return None
    records = []
    for interval, multiplicity in polynomial.intervals(eps=sp.Rational(1, 100000)):
        signs = []
        admissible = True
        for expression in (b_squared, mode_squared):
            numerator, denominator = sp.fraction(sp.cancel(expression))
            denominator_sign = sign_at_root(polynomial, interval, denominator)
            if denominator_sign == 0:
                admissible = False
                break
            signs.append(sign_at_root(polynomial, interval, numerator) * denominator_sign)
        if admissible and signs[0] > 0 and signs[1] >= 0:
            records.append({"interval": [str(value) for value in interval],
                            "multiplicity": int(multiplicity)})
    return records


def finite_squared_branch(equations, even_derivatives, variables, used_order):
    """Analyze a branch whose squared modes obey a finite linear system."""
    matrix, rhs = sp.linear_eq_to_matrix(equations, variables)
    rank = matrix.rank()
    if matrix.row_join(rhs).rank() > rank:
        return {"status": "excluded", "by_order": used_order, "reason": "Inconsistent linear constraints"}
    if rank != len(variables):
        return {"status": "unresolved", "reason": "The squared mode system is singular"}
    values = dict(zip(variables, matrix.inv() * rhs))
    record = {"squared_modes": {str(key): str(value) for key, value in values.items()}}
    if any(value < 0 for value in values.values()):
        return {**record, "status": "excluded", "by_order": used_order,
                "reason": "A squared real velocity would be negative"}
    for order, derivative in even_derivatives:
        remainder = sp.factor(derivative.subs(values))
        if remainder != 0:
            return {**record, "status": "excluded", "by_order": max(order, used_order),
                    "reason": "A required even derivative is nonzero", "remainder": str(remainder)}
    return {**record, "status": "unresolved", "reason": "A candidate survives the computed derivatives"}


def zero_mode_branch(derivatives, zero, other):
    """Include both b != 0 and b = 0 charts, including singular denominators."""
    bx, wx, reduced = reduce_branch(derivatives, zero, other, B, C, T)
    numerator, denominator = sp.fraction(sp.cancel(bx))
    # Cramer's numerator is a nonzero constant in t. Thus determinant zeros
    # make the original two linear equations inconsistent.
    require(sp.Poly(numerator, T).degree() == 0 and numerator != 0,
            "The ratio chart requires a separate singular numerator analysis")
    first = primitive_numerator(reduced[5], T)
    second = primitive_numerator(reduced[7], T)
    coprime = modular_coprimality(first, second)
    roots = feasible_roots(first, bx, wx)
    chart = {
        "b_squared": str(bx), "other_mode_squared": str(wx),
        "singular_denominator": str(denominator),
        "singular_numerator": str(numerator),
        "sixth_primitive_numerator": coefficient_strings(first),
        "eighth_primitive_numerator": coefficient_strings(second),
        "feasible_sixth_roots": roots,
        "coprimality": coprime,
        "status": "excluded" if coprime else "unresolved",
        "by_order": 6 if roots == [] else 8,
    }
    if roots == []:
        chart["status"] = "excluded"

    Z, W = sp.symbols("Z W", real=True)
    squared = [squared_polynomial(value.subs({zero: 0, B: 0}), (C, other), (Z, W))
               for value in derivatives]
    edge = finite_squared_branch(squared[1:4:2], [(6, squared[5]), (8, squared[7])], (Z, W), 4)
    excluded = chart["status"] == edge["status"] == "excluded"
    return {"status": "excluded" if excluded else "unresolved",
            "by_order": max(chart["by_order"], edge.get("by_order", 8)),
            "ratio_chart": chart, "b_zero_chart": edge}


def mixed_mode_branch(derivatives, ratio):
    """Treat pq != 0 and the linear factor in I^(5) equal to zero."""
    X, Y, Z = sp.symbols("X Y Z", real=True)
    values = [sp.factor(value.subs(C, ratio * B)) for value in derivatives]
    seventh = sp.cancel(values[6] / (P * Q * B))
    require(sp.denom(seventh).free_symbols.isdisjoint({B, P, Q}),
            "The seventh derivative must contain the expected velocity factors")
    even = [squared_polynomial(value, (B, P, Q), (X, Y, Z))
            for value in (values[1], values[3], values[5], values[7], seventh)]
    interior = finite_squared_branch([even[0], even[1], even[4]],
                                     [(6, even[2]), (8, even[3])], (X, Y, Z), 7)
    edge = finite_squared_branch([even[0].subs(X, 0), even[1].subs(X, 0)],
                                [(6, even[2].subs(X, 0)), (8, even[3].subs(X, 0))], (Y, Z), 4)
    excluded = interior["status"] == edge["status"] == "excluded"
    return {"status": "excluded" if excluded else "unresolved", "ratio": str(ratio),
            "by_order": max(interior.get("by_order", 8), edge.get("by_order", 8)),
            "b_nonzero_chart": interior, "b_zero_chart": edge}


def analyze_rectangle(half_width, half_height):
    x, y = sp.Rational(half_width), sp.Rational(half_height)
    if x <= 0 or y <= 0:
        raise ValueError("Rectangle half sides must be positive")
    if x == y:
        raise ValueError("The square uses square_pilot.py and its separate rank condition")
    diagonal = sp.sqrt(x**2 + y**2)
    if not diagonal.is_Rational:
        raise ValueError("This exact survey requires a rational half diagonal; use the u parameter")
    positions = [sp.Matrix(point) for point in [(x, y), (-x, y), (-x, -y), (x, -y)]]
    a, d = sp.symbols("a d", real=True)
    velocities = [sp.Matrix([a * X + B * Y + P * X * Y / (x * y),
                             C * X + d * Y + Q * X * Y / (x * y)]) for X, Y in positions]
    direct, _ = inertia_derivatives([1] * 4, positions, velocities)
    linear = sp.solve([direct[0], direct[2]], (a, d))
    require(linear == {a: 0, d: 0}, "Nonsquare linear constraints did not remove a and d")
    velocities = [velocity.subs(linear) for velocity in velocities]
    coefficients = position_taylor_coefficients([1] * 4, positions, velocities, 8)
    derivatives = inertia_derivatives_from_taylor([1] * 4, coefficients)
    for pair, jet in zip(direct, derivatives):
        check_zero(pair.subs(linear) - jet, "Independent rectangle derivative formulas")
    verify_potential_identity([1] * 4, coefficients, derivatives)
    check_zero(derivatives[4] - 36 * P * Q * (B / y**3 + C / x**3),
               "General rectangle fifth derivative")
    branches = {
        "p_zero": zero_mode_branch(derivatives, P, Q),
        "q_zero": zero_mode_branch(derivatives, Q, P),
        "linear_factor_zero": mixed_mode_branch(derivatives, -x**3 / y**3),
    }
    excluded = all(branch["status"] == "excluded" for branch in branches.values())
    return {
        "half_sides": [str(x), str(y)], "half_diagonal": str(diagonal),
        "u": str((diagonal - x) / y),
        "status": "excluded" if excluded else "unresolved",
        "by_order": max(branch["by_order"] for branch in branches.values()),
        "coefficient_order": "Descending powers of t = c/b",
        "branches": branches,
    }


def pythagorean_rectangle(parameter):
    u = sp.Rational(parameter)
    if not 0 < u < 1:
        raise ValueError("The shape parameter must satisfy 0 < u < 1")
    x, y = 1 - u**2, 2 * u
    common = sp.ilcm(x.q, y.q)
    integers = [int(x * common), int(y * common)]
    divisor = gcd(*integers)
    return tuple(sp.Integer(value // divisor) for value in integers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--u", nargs="+", default=None, help="Rational shape parameters between zero and one")
    group.add_argument("--half-sides", nargs=2, metavar=("X", "Y"), help="Positive rational half sides")
    parser.add_argument("--output", type=Path, help="Write exact branch certificates as JSON")
    args = parser.parse_args()
    parameters = args.u or ["5/12", "3/7", "7/16", "1/2", "3/5", "2/3",
                            "3/4", "4/5", "9/10", "19/20", "99/100"]
    shapes = [args.half_sides] if args.half_sides else [pythagorean_rectangle(value) for value in parameters]
    records = []
    started = perf_counter()
    for x, y in shapes:
        record = analyze_rectangle(x, y)
        records.append(record)
        print(f"{x}:{y}  {record['status']} through order {record['by_order']}", flush=True)
    output = {
        "schema": 1, "scope": "Each listed geometry, with all centered real planar velocities",
        "arithmetic": "Exact rational arithmetic, Sturm isolation, and polynomial coprimality",
        "all_rectangles_proved": False,
        "rectangles": records,
    }
    if args.output:
        args.output.write_text(json.dumps(output, indent=2) + "\n")
        print(f"Saved {args.output}")
    print(f"Elapsed: {perf_counter() - started:.2f} seconds")
    if any(record["status"] != "excluded" for record in records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
