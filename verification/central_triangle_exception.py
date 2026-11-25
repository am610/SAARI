"""Exact structural exclusion on a central configuration family inside Phi=0."""

import argparse
import json
from pathlib import Path

import sympy as sp

from central_triangle import (H, CRITICAL_MASS, VARIABLES, A, T, W, P, Q,
                              initial_identity, triangle_derivatives)
from rectangle_pilot import require
from square_pilot import check_zero


def radical_interval(value):
    value = sp.expand(value)
    coefficient = value.coeff(H)
    constant = sp.simplify(value-coefficient*H)
    require(constant.is_Rational and coefficient.is_Rational, "Expected a quadratic field coefficient")
    lower, upper = sp.Rational(433, 250), sp.Rational(1733, 1000)
    require(lower**2 < 3 < upper**2, "The rational square root bracket is invalid")
    endpoints = (constant+coefficient*lower, constant+coefficient*upper)
    return {"lower": str(min(endpoints)), "upper": str(max(endpoints)),
            "sqrt_three_bracket": [str(lower), str(upper)]}


def build_certificate():
    identity = initial_identity()
    derivatives = [value.as_expr() for value in triangle_derivatives(CRITICAL_MASS, 6, True)]
    scalar = sp.Poly(derivatives[4], W, P, Q, extension=H).coeff_monomial(P**3)
    check_zero(derivatives[4]-scalar*P*(P*P-3*Q*Q), "Critical fifth derivative factorization")
    scalar_bound = radical_interval(scalar)
    require(sp.Rational(scalar_bound["upper"]) < 0, "The critical fifth derivative scalar is not certified nonzero")
    rho = sp.cancel(9*(CRITICAL_MASS+3)/(3*(3*CRITICAL_MASS+H)))
    rotation = {A: -A/2+H*T/2, T: -H*A/2-T/2, P: -P/2-H*Q/2, Q: H*P/2-Q/2}
    check_zero((rotation[A]+rho*rotation[P]).subs({A: -rho*P, T: rho*Q}), "The critical kernel is preserved by triangle rotation")
    check_zero((rotation[T]-rho*rotation[Q]).subs({A: -rho*P, T: rho*Q}), "The critical kernel second rotation identity")
    check_zero((P*(P*P-3*Q*Q)).subs(rotation, simultaneous=True)-P*(P*P-3*Q*Q), "The fifth derivative zero rays are permuted by triangle rotation")
    check_zero(rotation[P].subs(P, -H*Q), "The first nonvertical zero ray rotates to p=0")
    check_zero((-P/2+H*Q/2).subs(P, H*Q), "The second nonvertical zero ray rotates to p=0")
    energy = sp.Poly(derivatives[1], W, P, Q, extension=H)
    beta = sp.simplify(energy.coeff_monomial(Q**2)/energy.coeff_monomial(W**2))
    require(sp.Rational(radical_interval(beta)["lower"]) > 0, "The critical energy coefficient is not positive")
    ratio = sp.Symbol("r", real=True)
    lam = CRITICAL_MASS+1/H
    sixth = sp.Poly(sp.expand(derivatives[5].subs({P: 0, W: ratio*Q})), Q)
    remainder = sum(coefficient*(lam/(ratio*ratio+beta))**(power//2)
                    for (power,), coefficient in sixth.terms())
    numerator = sp.fraction(sp.cancel(remainder, extension=H))[0]
    polynomial = sp.Poly(numerator, ratio, extension=H).monic()
    require(polynomial.degree() == 2, "The critical sixth derivative requires another velocity case")
    discriminant = sp.simplify(sp.discriminant(polynomial.as_expr(), ratio))
    discriminant_bound = radical_interval(discriminant)
    require(sp.Rational(discriminant_bound["upper"]) < 0, "The critical sixth derivative quadratic has a possible real root")
    # When p*(p**2-3*q**2)=0, one of the three triangle rotations
    # sends the mean velocity to p=0. If also q=0, the completed square
    # identity forces a=t=0, leaving only rigid rotation.
    return {"schema": 1, "scope": "Every centered real planar velocity at the equilateral triangle and central mass configuration",
            "identity": identity, "closed_mass_interval": "0<mu<=(81+64*sqrt(3))/249",
            "conclusion": "The first six inertia conditions force circular rigid rotation throughout the stated mass interval",
            "below_endpoint_derivative_order": 4, "endpoint_derivative_order": 6,
            "critical_fifth_scalar": str(scalar), "critical_fifth_scalar_bound": scalar_bound,
            "critical_energy_coefficient": str(beta), "critical_sixth_ratio_quadratic": str(polynomial.as_expr()),
            "critical_quadratic_discriminant": str(discriminant), "critical_discriminant_bound": discriminant_bound,
            "critical_velocity_branches": ["p=q=0 gives rigid rotation", "A triangle rotation sends every remaining fifth derivative zero ray to p=0, q!=0"],
            "lies_in_general_Phi_zero": True, "stated_mass_interval_complete": True,
            "equal_mass_case_proved": False, "all_positive_central_masses_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("central_triangle_exception_certificate.json"))
    args = parser.parse_args()
    data = build_certificate()
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(f"PASS  Structural exclusion on {data['closed_mass_interval']}")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
