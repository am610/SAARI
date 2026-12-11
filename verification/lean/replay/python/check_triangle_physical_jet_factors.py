"""Recompute the physical potential fractions and identify their slope denominators.

Given the directory containing golden6.sing and independent6.sing, compare
every coefficient of the normalized numerators to the archived inputs. Divide
the physical slope denominator exactly by the seven monic chart factors and
report the remaining unit and scale power for orders 2 through 5.
"""
import argparse
from pathlib import Path

from flint import fmpq_poly
from sympy import QQ
from check_triangle_angular_boundary import boundary_factors
from finite_triangle_elimination import reduced_jet_fractions
from finite_triangle_jets import build_profile
from generate_triangle_quadratic_jet_replay import read_jet


def check(directory, name):
    profile = build_profile(name)
    domain = profile.polynomials.domain
    fractions, _ = reduced_jet_fractions(profile, 6)
    _, lower = boundary_factors(name == "independent")
    lines = (directory / f"{name}6.sing").read_text().splitlines()
    for order, physical in enumerate(fractions, 2):
        line, = (s for s in lines if s.startswith(f"poly f{order}="))
        scale, rows = read_jet(line.split("=", 1)[1].removesuffix(";"), 2 if order < 4 else 4)
        stored = {(q,h,w): c for w, coeffs in enumerate(reversed(rows))
                  for h, slopes in enumerate(coeffs) for q, c in enumerate(slopes) if c}
        actual = {monomial: fmpq_poly([int(x*scale) for x in reversed(c.to_list())])
                  for monomial, c in physical.numerator.items()}
        if any(x*scale != int(x*scale) for c in physical.numerator.values() for x in c.to_list()):
            raise ValueError("Nonintegral coefficient at the archive clearing scale")
        if actual != stored:
            raise ValueError(f"{name} order {order} differs from the archive")
        d = physical.shape_denominator
        ring = d.ring
        exponents = []
        for low in lower:
            coeffs = [domain.new([QQ(int(x.p),int(x.q)) for x in reversed(list(c))]) for c in low]
            factor = ring.from_dict({(i,): c for i,c in enumerate(coeffs + [domain.one])})
            power = 0
            while True:
                quotient, remainder = d.div(factor)
                if remainder:
                    break
                d = quotient
                power += 1
            exponents.append(power)
        if d.degree() != 0:
            raise ArithmeticError(f"Unidentified physical denominator of degree {d.degree()}")
        print(name, order, "scale", physical.scale_power, "slope", exponents,
              "unit", d.LC.to_list(), "integer clearing", scale, "all coefficients matched", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--profile", choices=("golden", "independent"), required=True)
    args=parser.parse_args()
    check(args.directory, args.profile)
