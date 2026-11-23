"""Verified continuous exclusions from rational polynomial combinations.

Numerical linear algebra discovers constant multipliers. Verification uses
only exact rational arithmetic, a physical energy bound, and polynomial
coefficient bounds on a closed shape interval.
"""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ

from macaulay_certificate import homogeneous_monomials
from parallelogram_slice import K, geometry_record
from rectangle_pilot import require


ORDERS = (2, 4, 5, 6, 7, 8)


def load_equations(path):
    data = json.loads(path.read_text())
    require(data["characteristic"] == 0 and data["computed_through_order"] >= 8,
            "The interval proof needs exact characteristic zero equations through order eight")
    require(data["geometry"] == geometry_record(), "The saved geometry does not match the complete symbolic slice")
    generators = {}
    for record in data["derivatives"]:
        order = record["inertia_derivative_order"]
        if order not in ORDERS:
            continue
        terms = {}
        for term in record["terms"]:
            powers = tuple(term["powers"])
            require(sum(powers) <= (2 if order == 2 else order-2)
                    and sum(powers) % 2 == order % 2 and (powers[2]+powers[3]) % 2 == 0,
                    "A saved generator violates its exact degree or parity")
            terms[powers] = tuple(sp.Poly.from_list([sp.Rational(value) for value in term[side]], K, domain=QQ)
                                  for side in ("numerator", "denominator"))
        generators[order] = terms
    require(tuple(generators) == ORDERS, "The interval calculation lacks a necessary derivative generator")
    return data, generators


def block_description(degree=8):
    rows = [powers[:4] for powers in homogeneous_monomials(degree, 5)
            if sum(powers[:4]) % 2 == 0 and (powers[2]+powers[3]) % 2 == 0]
    columns = []
    for order in ORDERS:
        generator_degree = 2 if order == 2 else order-2
        for powers in homogeneous_monomials(degree-generator_degree, 5):
            if (sum(powers[:4])+generator_degree) % 2 == 0 and (powers[2]+powers[3]) % 2 == 0:
                columns.append((order, powers[:4]))
    return rows, columns


def common_denominator(data, generators):
    factors = [sp.Poly(sp.sympify(value), K, domain=QQ).monic()
               for value in data["geometry"]["allowed_denominator_factors"]]
    exponents = [0]*len(factors)
    for terms in generators.values():
        for _, denominator in terms.values():
            remaining = denominator
            for i, factor in enumerate(factors):
                exponent = 0
                while remaining.degree() >= factor.degree() and remaining.rem(factor).is_zero:
                    remaining = remaining.exquo(factor)
                    exponent += 1
                exponents[i] = max(exponents[i], exponent)
            require(remaining.degree() == 0 and remaining.LC() != 0,
                    "A coefficient has an untreated parameter denominator")
    denominator = sp.Poly(1, K, domain=QQ)
    for factor, exponent in zip(factors, exponents):
        denominator *= factor**exponent
    cleared = {order: {powers: numerator*denominator.exquo(divisor)
                       for powers, (numerator, divisor) in terms.items()}
               for order, terms in generators.items()}
    return denominator, cleared, exponents


def physical_velocity_bound(lower, upper, bound):
    require(sp.Rational(5, 4) < lower <= upper and bound > 0,
            "The closed interval or velocity bound is outside the physical domain")

    def geometry(value):
        r = (value+sp.Rational(15, 16)/value)/2
        b = (value-sp.Rational(15, 16)/value)/2
        g = r/4
        return b, r+sp.Rational(1, 4), r-sp.Rational(1, 4), b*b-g*g

    b0, plus, minus, determinant = geometry(lower)
    b1, _, _, _ = geometry(upper)
    potential_upper = 1+1/b0+1/(2*plus)+1/(2*minus)
    trace_upper = 1+b1*b1
    squared_bound = potential_upper*trace_upper/(4*determinant)
    require(bound**2 >= squared_bound, "The selected velocity box does not contain every physical candidate")
    return {"potential_upper": str(potential_upper), "gram_trace_upper": str(trace_upper),
            "gram_determinant_lower": str(determinant), "component_squared_bound": str(squared_bound),
            "box_component_bound": str(bound),
            "argument": "I_second=0 gives the sum of the three Gram velocity norms equal to U/4; lambda_min(G)>=det(G)/trace(G)"}


def combination_bound(data, generators, multipliers, center, velocity_bound, degree=8, parameter_scale=1):
    rows, columns = block_description(degree)
    require(len(multipliers) == len(columns), "The polynomial multiplier count disagrees with the fixed block")
    denominator, cleared, exponents = common_denominator(data, generators)
    # Work in x=(k-center)/parameter_scale. Multipliers are polynomials in x.
    shifted = {}
    for order, terms in cleared.items():
        shifted[order] = {}
        for powers, polynomial in terms.items():
            coefficients = list(reversed(polynomial.shift(center).all_coeffs()))
            shifted[order][powers] = sp.Poly.from_list(
                list(reversed([value*parameter_scale**i for i, value in enumerate(coefficients)])), K, domain=QQ)
    values = {powers: sp.Poly(0, K, domain=QQ) for powers in rows}
    for coefficient, (order, multiplier) in zip(multipliers, columns):
        if not coefficient:
            continue
        coefficient = sp.Poly(coefficient, K, domain=QQ)
        for powers, polynomial in shifted[order].items():
            target = tuple(a+b for a, b in zip(powers, multiplier))
            values[target] += coefficient*polynomial
    constant = values[(0, 0, 0, 0)].eval(0)
    require(constant > 0, "The rational polynomial combination has no positive constant at the center")
    totals = []
    for powers, polynomial in values.items():
        shifted_coefficients = list(reversed(polynomial.all_coeffs()))
        weight = velocity_bound**sum(powers)
        for i, coefficient in enumerate(shifted_coefficients):
            if not any(powers) and i == 0:
                continue
            while len(totals) <= i:
                totals.append(sp.S.Zero)
            totals[i] += abs(coefficient)*weight
    error = sp.Poly.from_list(list(reversed(totals)), K, domain=QQ)
    return constant, error, denominator, exponents


def discover(generators, center, velocity_bound, degree=8):
    # SciPy is needed only for discovery. Saved certificates verify without it.
    import numpy as np
    from scipy.linalg import lstsq

    rows, columns = block_description(degree)
    lookup = {powers: i for i, powers in enumerate(rows)}
    matrix = np.zeros((len(rows), len(columns)))
    weights = np.array([float(velocity_bound**sum(powers)) for powers in rows])
    for j, (order, multiplier) in enumerate(columns):
        for powers, (numerator, denominator) in generators[order].items():
            target = tuple(a+b for a, b in zip(powers, multiplier))
            matrix[lookup[target], j] = float(numerator.eval(center)/denominator.eval(center))
    matrix *= weights[:, None]
    scales = np.linalg.norm(matrix, axis=0)
    require(np.all(scales > 0), "A discovery column vanishes at the center")
    matrix /= scales
    target = np.zeros(len(rows))
    target[lookup[(0, 0, 0, 0)]] = 1
    values, _, _, _ = lstsq(matrix, target, cond=1e-14)
    return [sp.Rational(float(value)) for value in values/scales]


def discover_polynomial(generators, center, velocity_bound, multiplier_degree, parameter_scale):
    import numpy as np
    from numpy.polynomial.chebyshev import chebfit, cheb2poly

    nodes = np.cos(np.pi*(np.arange(multiplier_degree+1)+.5)/(multiplier_degree+1))
    samples = []
    for node in nodes:
        point = center+parameter_scale*sp.Rational(float(node))
        samples.append([float(value) for value in discover(generators, point, velocity_bound)])
    coefficients = chebfit(nodes, np.array(samples), multiplier_degree)
    result = []
    for column in coefficients.T:
        powers = cheb2poly(column)
        result.append(sp.Poly.from_list([sp.Rational(float(value)) for value in reversed(powers)], K, domain=QQ))
    return result


def verify_certificate(certificate, equations_path):
    require(hashlib.sha256(equations_path.read_bytes()).hexdigest() == certificate["equations_sha256"],
            "The symbolic equations differ from the certified input")
    data, generators = load_equations(equations_path)
    center, radius = map(sp.Rational, (certificate["center"], certificate["radius"]))
    require(certificate["closed_k_interval"] == [str(center-radius), str(center+radius)]
            and certificate["fixed_elliptic_parameter"] == "1/4"
            and certificate["interval_exclusion_proved"] is True
            and certificate["entire_slice_exclusion_proved"] is False
            and certificate["derivatives_checked_through"] == 8,
            "The recorded proof scope or interval disagrees with the certified calculation")
    bound = sp.Rational(certificate["velocity_component_bound"])
    parameter_scale = sp.Rational(certificate.get("multiplier_parameter_scale", "1"))
    require(parameter_scale > 0, "The multiplier parameter scale must be positive")
    multipliers = ([sp.Poly.from_list(list(map(sp.Rational, value)), K, domain=QQ)
                    for value in certificate["polynomial_multipliers"]] if "polynomial_multipliers" in certificate else
                   list(map(sp.Rational, certificate["multipliers"])))
    energy = physical_velocity_bound(center-radius, center+radius, bound)
    constant, error, denominator, exponents = combination_bound(
        data, generators, multipliers, center, bound, certificate["polynomial_degree"], parameter_scale)
    value = error.eval(radius/parameter_scale)
    require(constant > value, "The exact interval error bound does not prove strict positivity")
    require(str(constant) == certificate["positive_constant"]
            and [str(v) for v in error.all_coeffs()] == certificate["absolute_error_polynomial"]
            and str(value) == certificate["error_bound"], "The recorded exact positivity bounds disagree")
    require(energy == certificate["physical_velocity_bound"], "The saved physical energy bound disagrees")
    require(exponents == certificate["common_denominator_factor_exponents"], "The saved parameter denominator factors disagree")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("parallelogram_slice_equations.json"))
    parser.add_argument("--center", default="2")
    parser.add_argument("--velocity-bound", default="2")
    parser.add_argument("--multiplier-degree", type=int, default=0)
    parser.add_argument("--parameter-scale", default="1/100")
    parser.add_argument("--output", type=Path, default=Path("parallelogram_slice_interval_certificate.json"))
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        verify_certificate(json.loads(args.verify.read_text()), args.equations)
        print("PASS  Exact continuous interval certificate")
        return
    data, generators = load_equations(args.equations)
    center, bound = map(sp.Rational, (args.center, args.velocity_bound))
    if args.multiplier_degree < 0:
        raise ValueError("The multiplier degree must be nonnegative")
    parameter_scale = sp.Rational(args.parameter_scale) if args.multiplier_degree else sp.S.One
    require(parameter_scale > 0, "The multiplier parameter scale must be positive")
    multipliers = (discover_polynomial(generators, center, bound, args.multiplier_degree, parameter_scale)
                   if args.multiplier_degree else [sp.Poly(value, K, domain=QQ) for value in discover(generators, center, bound)])
    constant, error, denominator, exponents = combination_bound(data, generators, multipliers, center, bound,
                                                                parameter_scale=parameter_scale)
    radius = sp.Rational(1, 100) if not args.multiplier_degree else parameter_scale
    while radius > sp.Rational(1, 10**30):
        try:
            energy = physical_velocity_bound(center-radius, center+radius, bound)
            if error.eval(radius/parameter_scale) < constant:
                break
        except ArithmeticError:
            pass
        radius /= 10
    else:
        raise ArithmeticError("No interval certified with the discovered rational multipliers")
    certificate = {"schema": 1, "scope": "Every centered real planar velocity on the stated closed S=1/4 shape interval",
                   "equations_path": args.equations.name,
                   "equations_sha256": hashlib.sha256(args.equations.read_bytes()).hexdigest(),
                   "center": str(center), "radius": str(radius),
                   "closed_k_interval": [str(center-radius), str(center+radius)],
                   "fixed_elliptic_parameter": "1/4", "velocity_component_bound": str(bound),
                   "polynomial_degree": 8, "derivatives_checked_through": 8,
                   "polynomial_multipliers": [[str(value) for value in polynomial.all_coeffs()] for polynomial in multipliers],
                   "multiplier_parameter_scale": str(parameter_scale), "multiplier_degree": args.multiplier_degree,
                   "positive_constant": str(constant), "absolute_error_polynomial": [str(value) for value in error.all_coeffs()],
                   "error_bound": str(error.eval(radius/parameter_scale)), "physical_velocity_bound": energy,
                   "common_denominator_factor_exponents": exponents,
                   "interval_exclusion_proved": True, "entire_slice_exclusion_proved": False,
                   "argument": "The cleared rational combination of necessary derivative equations is strictly positive on the complete physical velocity box throughout the closed parameter interval"}
    verify_certificate(certificate, args.equations)
    args.output.write_text(json.dumps(certificate, indent=2)+"\n")
    print(f"PASS  Exact exclusion on {certificate['closed_k_interval']}")
    print(f"Positive error margin ratio: {float((constant-error.eval(radius/parameter_scale))/constant):.8g}")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
