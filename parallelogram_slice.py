"""Exact Newtonian derivative equations on the complete S=1/4 shape slice.

The remaining shape parameter is k>5/4. A positive pivot eliminates the
two constrained velocity components without losing a physical parameter.
This module computes equations and records their denominators. Computing
the equations alone does not prove exclusion of the complete slice.
"""

import argparse
from itertools import combinations
import json
from math import factorial
from pathlib import Path
from time import perf_counter

import sympy as sp
from sympy.polys.domains import QQ, GF
from sympy.polys.fields import field
from sympy.polys.rings import ring

from parallelogram_gram import SIGNS
from rectangle_pilot import require


K = sp.Symbol("k")
VARIABLES = sp.symbols("c d p q", real=True)


def slice_geometry(prime=None):
    domain = QQ if prime is None else GF(prime)
    F, k = field((K,), domain)
    s = F(1) / 4
    r = (k + (1 - s*s) / k) / 2
    b = (k - (1 - s*s) / k) / 2
    plus, minus, g = r + s, r - s, r*s
    metric = ((F.one, g), (g, b*b))
    au = -1 - (1+g)/(2*plus**3) - (1-g)/(2*minus**3)
    av = -g - (g+b*b)/(2*plus**3) - (g-b*b)/(2*minus**3)
    bu = -g/b**3 - (1+g)/(2*plus**3) + (1-g)/(2*minus**3)
    bv = -b*b/b**3 - (g+b*b)/(2*plus**3) + (g-b*b)/(2*minus**3)
    pivot = av - g*au
    determinant = b*b-g*g
    require(pivot == -determinant*(1/plus**3-1/minus**3)/2,
            "The positive slice pivot identity failed")
    ay_c, ay_d = -(bu-g*au)/pivot, -(bv-b*b*au)/pivot
    ax_c, ax_d = -g*ay_c-g, -g*ay_d-b*b
    coefficients = ((ax_c, ax_d), (ay_c, ay_d), (F.one, F.zero), (F.zero, F.one))
    for column in range(2):
        require(sum((value*row[column] for value, row in zip((1, g, g, b*b), coefficients)), F.zero) == 0
                and sum((value*row[column] for value, row in zip((au, av, bu, bv), coefficients)), F.zero) == 0,
                "The complete symbolic slice velocity kernel failed")
    return F, k, b, plus, minus, metric, coefficients, pivot


def positive_shift_certificate(polynomial):
    polynomial = sp.Poly(polynomial, K, domain=QQ)
    shifted = polynomial.shift(sp.Rational(5, 4))
    nonzero = [value for value in shifted.all_coeffs() if value]
    require(nonzero and all(value > 0 for value in nonzero),
            "A denominator needs an additional physical root classification")
    return {"coefficients": [str(value) for value in polynomial.all_coeffs()],
            "shifted_coefficients": [str(value) for value in shifted.all_coeffs()],
            "argument": "Every nonzero coefficient after k=5/4+x is positive, so there is no zero for x>0"}


def geometry_record():
    F, _, b, plus, minus, metric, coefficients, pivot = slice_geometry()
    numerator, denominator = sp.fraction(pivot.as_expr())
    factors = (K, 4*K-5, 4*K-3, 4*K+3, 4*K+5, 16*K**2-15,
               16*K**2-8*K+15, 16*K**2+8*K+15, 768*K**4+1504*K**2+675)
    return {"fixed_elliptic_parameter": "1/4", "remaining_parameter": "k", "physical_domain": "k>5/4",
            "side_length": str(b.as_expr()), "half_diagonal_lengths": [str(plus.as_expr()), str(minus.as_expr())],
            "gram_metric": [[str(value.as_expr()) for value in row] for row in metric],
            "velocity_component_order": ["alpha_x", "alpha_y", "beta_x", "beta_y"],
            "kernel_coefficients_in_c_d": [[str(value.as_expr()) for value in row] for row in coefficients],
            "free_centered_velocity_variables": [str(value) for value in VARIABLES],
            "centered_velocity_dimension_before_constraints": 6,
            "velocity_dimension_after_constraints": 4,
            "pivot": str(sp.factor(pivot.as_expr())),
            "pivot_numerator_positive": positive_shift_certificate(numerator),
            "pivot_denominator_positive": positive_shift_certificate(denominator),
            "allowed_denominator_factors": [str(value) for value in factors],
            "denominator_factor_positivity": [positive_shift_certificate(value) for value in factors]}


def rational_record(value):
    return {"numerator": [str(coefficient) for coefficient in sp.Poly(value.numer.as_expr(), K).all_coeffs()],
            "denominator": [str(coefficient) for coefficient in sp.Poly(value.denom.as_expr(), K).all_coeffs()]}


def derivative_record(polynomial, order):
    return {"inertia_derivative_order": order, "velocity_degree_bound": 2 if order == 2 else order-2,
            "terms": [{"powers": list(powers), **rational_record(value)} for powers, value in polynomial.terms()]}


def slice_derivatives(order=8, prime=None, progress=None):
    if not 4 <= order <= 10:
        raise ValueError("Supported derivative orders run from four through ten")
    F, _, b, plus, minus, metric, basis, _ = slice_geometry(prime)
    R, c, d, p, q = ring(VARIABLES, F.to_domain())
    modes = [c*row[0] + d*row[1] for row in basis]
    jets = [[(R(first), R(second)),
             (first*modes[0]+second*modes[2]+first*second*p,
              first*modes[1]+second*modes[3]+first*second*q)] for first, second in SIGNS]

    def dot(first, second):
        return sum((first[i]*metric[i][j]*second[j] for i in range(2) for j in range(2)), R.zero)

    pairs = {}
    for i, j in combinations(range(4), 2):
        dx, dy = [SIGNS[i][axis]-SIGNS[j][axis] for axis in range(2)]
        radius = F(2) if dy == 0 else 2*b if dx == 0 else 2*plus if dx == dy else 2*minus
        pairs[i, j] = ([], [], radius)
    derivatives = [R.zero]
    for n in range(order-1):
        acceleration = [[R.zero, R.zero] for _ in SIGNS]
        potential = R.zero
        for (i, j), (squared, inverse, radius) in pairs.items():
            delta = [tuple(jets[i][a][axis]-jets[j][a][axis] for axis in range(2)) for a in range(n+1)]
            squared.append(sum((dot(delta[a], delta[n-a]) for a in range(n+1)), R.zero))
            if n == 0:
                require(squared[0] == R.ground_new(radius**2), "An initial symbolic radius disagrees with the Gram metric")
                inverse.append(R.ground_new(1/radius**3))
            else:
                inverse.append(sum(((-F(1)/2*a-n)*squared[a]*inverse[n-a] for a in range(1, n+1)), R.zero)
                               / (n*squared[0]))
            potential += sum((squared[a]*inverse[n-a] for a in range(n+1)), R.zero)
            for axis in range(2):
                force = sum((delta[a][axis]*inverse[n-a] for a in range(n+1)), R.zero)
                acceleration[i][axis] -= force
                acceleration[j][axis] += force
        for i in range(4):
            jets[i].append(tuple(value/((n+1)*(n+2)) for value in acceleration[i]))
        inertia_order = n+2
        derivative = factorial(inertia_order)*sum((sum((dot(body[a], body[inertia_order-a])
                                                        for a in range(inertia_order+1)), R.zero)
                                                  for body in jets), R.zero)
        if inertia_order >= 3:
            require(derivative == 2*factorial(n)*potential, "The symbolic slice potential identity failed")
        derivatives.append(derivative)
        if progress:
            progress(inertia_order, derivatives)
    require(derivatives[2] == R.zero, "The symbolic third inertia derivative did not vanish")
    return derivatives


def expressions_from_record(data):
    result = []
    for record in data["derivatives"]:
        value = 0
        for term in record["terms"]:
            numerator = sp.Poly.from_list([sp.Rational(x) for x in term["numerator"]], K).as_expr()
            denominator = sp.Poly.from_list([sp.Rational(x) for x in term["denominator"]], K).as_expr()
            value += numerator/denominator*sp.prod(variable**power for variable, power in zip(VARIABLES, term["powers"]))
        result.append(value)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, default=8)
    parser.add_argument("--prime", type=int)
    parser.add_argument("--output", type=Path, default=Path("parallelogram_slice_equations.json"))
    args = parser.parse_args()
    started = perf_counter()
    data = {"schema": 1, "scope": "Exact derivative equations on the S=1/4 slice; exclusion not yet certified",
            "entire_slice_exclusion_proved": False, "characteristic": args.prime or 0,
            "geometry": geometry_record(), "derivatives": []}

    def save(order, derivatives):
        data["derivatives"] = [derivative_record(value, n) for n, value in enumerate(derivatives, 1)]
        data["computed_through_order"] = order
        args.output.write_text(json.dumps(data, indent=2)+"\n")
        print(f"Computed derivative {order}: {len(derivatives[-1])} terms, {perf_counter()-started:.2f} seconds", flush=True)

    slice_derivatives(args.order, args.prime, save)
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
