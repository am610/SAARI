"""Exact derivative exclusion for the equal mass rhombus family.

The diagonal half lengths are x=1-u**2 and y=2*u. The square uses its
separate control. All centered planar velocities are retained before the
first and third derivative constraints are imposed.
"""

import argparse
import json
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.fields import field

from rectangle_exceptions import modular_resultant_certificate, reduced_even_numerators
from rectangle_family import B, C, P, Q, coefficient_strings
from rectangle_global import (SQUARE, critical_parameter_certificate, integer_polynomial,
                              linear_and_remainder_certificate, parameter_parts, physical_factor_record,
                              zero_velocity_chart)
from rectangle_pilot import require
from rectangle_symbolic import RATIO, U, family_derivatives, solve_field_linear


def verify_initial_reduction():
    x, y, radius = 1 - U**2, 2 * U, 1 + U**2
    a, d = sp.symbols("a d", real=True)
    positions = [sp.Matrix(point) for point in ((x, 0), (-x, 0), (0, y), (0, -y))]
    velocities = [sp.Matrix([a * point[0] + B * point[1], C * point[0] + d * point[1]])
                  + (1 if index < 2 else -1) * sp.Matrix([P, Q]) for index, point in enumerate(positions)]
    first = 2 * sum(point.dot(velocity) for point, velocity in zip(positions, velocities))
    third = sp.S.Zero
    for i in range(4):
        for j in range(i + 1, 4):
            distance = 2 * x if (i, j) == (0, 1) else 2 * y if (i, j) == (2, 3) else radius
            third -= 2 * (positions[i] - positions[j]).dot(velocities[i] - velocities[j]) / distance**3
    require(sp.cancel(first - 4 * (x**2 * a + y**2 * d)) == 0
            and sp.cancel(third + a / x + d / y + 8 * (x**2 * a + y**2 * d) / radius**3) == 0,
            "The complete rhombus linear reduction is incorrect")
    linear = sp.linear_eq_to_matrix([first, third], (a, d))[0]
    determinant = sp.factor(linear.det())
    cases = physical_factor_record(parameter_parts(determinant)[0])
    return {"first": str(sp.factor(first)), "third": str(sp.factor(third)),
            "determinant": str(determinant), "rank_loss_factors": cases,
            "full_centered_velocity_dimension": 6, "nonsquare_reduction": "a=d=0"}


def mixed_branch(derivatives):
    K, u = field((U,), QQ)
    x, y = 1 - u**2, 2 * u
    lb, lc = y**2 * (y**2 - 4 * x**2), x**2 * (x**2 - 4 * y**2)
    require(sp.gcd(sp.Poly(lb.as_expr(), U), sp.Poly(lc.as_expr(), U)).degree() == 0,
            "The fifth derivative coefficient vector has an untreated common zero")
    expected = 576 * P * Q * (lb.as_expr() * B + lc.as_expr() * C) / (1 + U**2)**7
    require(sp.cancel(derivatives[4] - expected) == 0, "Rhombus fifth derivative factorization failed")
    polynomials = [sp.Poly(value, B, C, P, Q) for value in derivatives]

    def mapped(polynomial, shift=(0, 0, 0)):
        result = {}
        for (ib, ic, ip, iq), coefficient in polynomial.terms():
            powers = (ib + ic - shift[0], ip - shift[1], iq - shift[2])
            require(all(value >= 0 and value % 2 == 0 for value in powers), "Unexpected mixed mode factor")
            powers = tuple(value // 2 for value in powers)
            result[powers] = result.get(powers, K.zero) + K.from_expr(coefficient) * lc**ib * (-lb)**ic
        return result

    equations = [mapped(polynomials[1]), mapped(polynomials[3]), mapped(polynomials[6], (1, 1, 1))]
    determinant, modes = solve_field_linear(equations, [(1, 0, 0), (0, 1, 0), (0, 0, 1)], K)
    remainders = []
    for order in (6, 8):
        value = K.zero
        for (iz, ip, iq), coefficient in mapped(polynomials[order - 1]).items():
            value += coefficient * modes[0]**iz * modes[1]**ip * modes[2]**iq
        remainders.append(value.as_expr())
    return {"fifth_coefficient_b": str(lb.as_expr()), "fifth_coefficient_c": str(lc.as_expr()),
            "parameterization": "b=coefficient_c*z, c=-coefficient_b*z; no division by either coefficient",
            "nonzero_z": linear_and_remainder_certificate(
                determinant.as_expr(), (determinant * modes[0]).as_expr(), remainders),
            "zero_z": zero_velocity_chart(derivatives, (P, Q))}


def mobius_fraction(value, K):
    numerator = sp.Poly(value.numer.as_expr(), U)
    denominator = sp.Poly(value.denom.as_expr(), U)
    transformed_n = numerator.transform(sp.Poly(1 - U, U), sp.Poly(1 + U, U))
    transformed_d = denominator.transform(sp.Poly(1 - U, U), sp.Poly(1 + U, U))
    return (K.from_expr(transformed_n.as_expr()) / K.from_expr(transformed_d.as_expr())
            * (1 + K.gens[0])**(denominator.degree() - numerator.degree()))


def verify_axis_exchange(derivatives):
    K, u = field((U,), QQ)
    scale = 2 / (1 + u)**2
    checked = 0
    for order, expression in enumerate(derivatives, 1):
        polynomial = sp.Poly(expression, B, C, P, Q)
        for (ib, ic, ip, iq), coefficient in polynomial.terms():
            if coefficient == 0:
                continue
            opposite = K.from_expr(polynomial.coeff_monomial(B**ic * C**ib * P**iq * Q**ip))
            exponent_twice = 4 - 3 * order + 3 * (ib + ic) + ip + iq
            require(exponent_twice % 2 == 0, "Axis exchange produced a fractional net scale exponent")
            left = mobius_fraction(K.from_expr(coefficient), K)
            right = (-1)**(ib + ic + iq) * scale**(exponent_twice // 2) * opposite
            require(left == right, "Axis exchange coefficient identity failed")
            checked += 1
    return {"coefficient_identities_checked": checked, "through_derivative": len(derivatives),
            "parameter_map": "u -> (1-u)/(1+u)", "length_scale": "2/(1+u)**2",
            "velocity_map": "b -> -c, c -> -b, p -> q, q -> -p",
            "all_order_argument": "Newton's pair force is equivariant under rotation and equal mass relabeling"}


def zero_mode_family():
    derivatives = family_derivatives(10, zero_mode=P, geometry="rhombus")
    raw = reduced_even_numerators(derivatives, P, (6, 8, 10))
    print("PASS  Rhombus p=0 raw numerators through order ten", flush=True)
    polynomials = [sp.Poly(value, RATIO, domain=QQ.poly_ring(U)) for value in raw]
    contents = []
    for polynomial in polynomials:
        content, _ = polynomial.primitive()
        require(sp.sympify(content).is_Rational, "A raw numerator has an untreated parameter content")
        contents.append(str(content))
    resultant = sp.resultant(raw[0], raw[1], RATIO)
    unit, factors = sp.factor_list(resultant, U)
    # The Cramer numerator is independent of the ratio variable.
    p2 = sp.Poly(derivatives[1], B, C, P, Q)
    p4 = sp.Poly(derivatives[3], B, C, P, Q)
    nx = (-p2.coeff_monomial(1) * p4.coeff_monomial(Q**2)
          + p2.coeff_monomial(Q**2) * p4.coeff_monomial(1))
    nx_numerator = parameter_parts(nx)[0]
    records = []
    for factor, multiplicity in factors:
        polynomial = integer_polynomial(factor, U)
        record = {"coefficients": coefficient_strings(polynomial), "degree": polynomial.degree(),
                  "multiplicity": int(multiplicity)}
        if polynomial.monic() == SQUARE.monic():
            record["category"] = "square"
        elif nx_numerator.rem(polynomial).is_zero:
            record["category"] = "critical_cramer_zero"
            record["direct_certificate"] = critical_parameter_certificate(derivatives, P, polynomial)
            print(f"PASS  Rhombus critical factor of degree {polynomial.degree()}", flush=True)
        else:
            try:
                classified = physical_factor_record(polynomial)
                record["category"] = "no_nonsquare_physical_root"
                record["domain_check"] = classified
            except ArithmeticError:
                record["category"] = "excluded_by_tenth_derivative"
                record["higher_certificate"] = modular_resultant_certificate(raw[0], raw[2], polynomial)
                print(f"PASS  Rhombus ordinary factor of degree {polynomial.degree()} excluded by order ten", flush=True)
        records.append(record)
    critical_factors = [("critical_cramer_zero", sp.Poly.from_list([int(value) for value in item["coefficients"]], U))
                        for item in records if item["category"] == "critical_cramer_zero"]
    nx_classification = physical_factor_record(nx_numerator, critical_factors)
    return {"sixth_numerator": str(raw[0]), "eighth_numerator": str(raw[1]), "tenth_numerator": str(raw[2]),
            "constant_contents": contents, "resultant_degree": int(sp.degree(resultant, U)), "resultant_unit": str(unit),
            "resultant_factors": records, "cramer_numerator_factors": nx_classification,
            "b_zero_chart": zero_velocity_chart(derivatives, (C, Q))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("rhombus_global_certificate.json"))
    args = parser.parse_args()
    started = perf_counter()
    initial = verify_initial_reduction()
    derivatives = family_derivatives(8, geometry="rhombus")
    mixed = mixed_branch(derivatives)
    exchange = verify_axis_exchange(derivatives)
    print("PASS  Rhombus linear reduction, mixed branch, and axis exchange identities", flush=True)
    zero = zero_mode_family()
    output = {"schema": 1, "scope": "Every nonsquare rhombus with four identical positive masses and all centered real planar velocities",
              "parameter_domain": "0<u<1, excluding the square u**2+2*u-1=0",
              "conclusion": "No centered real velocity makes all ten inertia derivatives vanish",
              "rhombus_family_exclusion_complete": True, "all_parallelograms_proved": False,
              "initial_reduction": initial, "mixed_branch": mixed, "axis_exchange": exchange,
              "p_zero_branch": zero, "q_zero_branch": "Follows from the p=0 family by rotation and axis exchange"}
    args.output.write_text(json.dumps(output, indent=2) + "\n")
    print(f"Saved {args.output}; elapsed {perf_counter() - started:.2f} seconds")


if __name__ == "__main__":
    main()
