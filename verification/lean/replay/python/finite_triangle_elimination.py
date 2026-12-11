"""Eliminate the four second-order seed coefficients at a finite triangular end.

Normalize the signed exterior lengths to (h u, h v, h). Use the slope q
through (1, 1) to parametrize their conic, and write w=iL. The resulting
Singular input contains the necessary potential numerators and the
nonvanishing product for this chart. No conserved pair is specialized.
"""

import argparse
from pathlib import Path
from typing import NamedTuple

from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

from finite_triangle_jets import (
    build_profile,
    conservation_coefficients,
    verify_free_coefficient,
    verify_leading_coefficients,
)
from rectangle_pilot import require


class RationalSeed(NamedTuple):
    numerator: object
    shape_denominator: object
    scale_power: int


class SeedSubstitution:
    """Sparse arithmetic with denominators in the shape slope and scale."""

    def __init__(self, domain):
        self.shapes, self.q = field("q", domain)
        self.Q = self.shapes.ring
        self.R, _, self.h, self.w = ring("q,h,w", domain)

    def embed_shape(self, poly):
        return self.R.from_dict({(i, 0, 0): c for (i,), c in poly.items()})

    def seed(self, shape, scale=0, angular=0):
        return RationalSeed(
            self.embed_shape(shape.numer) * self.h ** max(scale, 0) * self.w**angular,
            shape.denom,
            max(-scale, 0),
        )

    def normalize(self, numerator, shape_denominator, scale_power):
        if not numerator:
            return self.seed(self.shapes.zero)
        shift = min(scale_power, min(h for _, h, _ in numerator.monoms()))
        coefficients = {}
        for (q, h, w), coefficient in numerator.items():
            coefficients.setdefault((h - shift, w), {})[(q,)] = coefficient
        univariate = {key: self.Q.from_dict(value) for key, value in coefficients.items()}
        common = shape_denominator
        for coefficient in univariate.values():
            if common.degree() <= 0:
                break
            common = common.gcd(coefficient)
        reduced = self.R.from_dict(
            {
                (q, h, w): coefficient
                for (h, w), poly in univariate.items()
                for (q,), coefficient in poly.exquo(common).items()
            }
        )
        return RationalSeed(reduced, shape_denominator.exquo(common), scale_power - shift)

    def evaluate(self, poly, values):
        if not poly:
            return self.seed(self.shapes.zero)
        exponents = tuple(map(max, zip(*poly.monoms())))
        powers = [
            [self.R.one] + [v.numerator**i for i in range(1, degree + 1)]
            for v, degree in zip(values, exponents)
        ]
        denominators = [
            [v.shape_denominator**i for i in range(degree + 1)] for v, degree in zip(values, exponents)
        ]
        common, scale_power = self.Q.one, 0
        terms = []
        for monomial, coefficient in poly.terms():
            denominator, shift = self.Q.one, 0
            for i, power in enumerate(monomial):
                denominator *= denominators[i][power]
                shift += values[i].scale_power * power
            terms.append((monomial, coefficient, denominator, shift))
            common = common.lcm(denominator)
            scale_power = max(scale_power, shift)
        ratios = {}
        numerator = self.R.zero
        for monomial, coefficient, denominator, shift in terms:
            key = tuple(denominator.terms())
            if key not in ratios:
                ratios[key] = self.embed_shape(common.exquo(denominator))
            term = ratios[key] * self.h ** (scale_power - shift) * coefficient
            for i, power in enumerate(monomial):
                term *= powers[i][power]
            numerator += term
        return self.normalize(numerator, common, scale_power)

    def combine(self, left, lc, right, rc):
        common = left.shape_denominator.lcm(right.shape_denominator)
        scale_power = max(left.scale_power, right.scale_power)
        numerator = sum(
            coefficient
            * value.numerator
            * self.h ** (scale_power - value.scale_power)
            * self.embed_shape(common.exquo(value.shape_denominator))
            for value, coefficient in ((left, lc), (right, rc))
        )
        return self.normalize(numerator, common, scale_power)


def exterior_seeds(profile, subst):
    F, q = subst.shapes, subst.q
    x1, x2, x3 = (F.ground_new(p.const()) for p in profile.plus)
    ratio = (x3 - x1) / (x3 - x2)
    u = (2 * ratio * q - ratio * q * q - 1) / (1 - ratio * q * q)
    v = 1 + q * (u - 1)
    bscale = (u * u - 1) / (x3 - x1)
    require(not (v * v - 1 - bscale * (x3 - x2)).numer, "the exterior length conic is parametrized")
    a = x3 + 1 / bscale
    interior_inertia = F.ground_new(sum(x * y for x, y in zip(profile.plus, profile.minus)).const())
    mu = QQ(3, 4)
    vx = subst.seed(1 / (mu * bscale), scale=-2, angular=1)
    vy = subst.combine(subst.seed(-interior_inertia / (mu * a)), 1, subst.seed(-1 / (mu * a), angular=1), 1)
    missing = subst.seed(F.zero)
    exterior = (
        subst.seed(a),
        subst.seed(bscale, scale=2),
        vx,
        vy,
        missing,
        missing,
        subst.seed(1 / u, scale=-1),
        subst.seed(1 / v, scale=-1),
        subst.seed(F.one, scale=-1),
    )
    return exterior, (a, bscale, u, v)


def reduced_jet_fractions(profile, order):
    """Return each normalized jet together with its slope and scale denominator."""
    inertia, potential = conservation_coefficients(profile, order)
    verify_leading_coefficients(profile, inertia, potential)
    verify_free_coefficient(profile, inertia, potential)
    subst = SeedSubstitution(profile.polynomials.domain)
    values, admissible = exterior_seeds(profile, subst)
    cx, cy = profile.polynomials.gens[4:6]
    cI, dI = (inertia[4].diff(v).const() for v in (cx, cy))
    cU, dU = (potential[1].diff(v).const() for v in (cx, cy))
    i0, u0 = (subst.evaluate(poly, values) for poly in (inertia[4], potential[1]))
    determinant = cI * dU - dI * cU
    require(determinant, "the seed equations have an invertible linear part")
    x2 = subst.combine(u0, dI / determinant, i0, -dU / determinant)
    y2 = subst.combine(i0, cU / determinant, u0, -cI / determinant)
    values = values[:4] + (x2, y2) + values[6:]
    for coefficient in (inertia[2], inertia[4], potential[1]):
        require(not subst.evaluate(coefficient, values).numerator, "the solved seed equations vanish")
    saturation = subst.Q.one
    reduced = []
    for coefficient in potential[2:]:
        result = subst.evaluate(coefficient, values)
        reduced.append(result)
        saturation = saturation.lcm(result.shape_denominator.sqf_part())
    for value in values:
        saturation = saturation.lcm(value.shape_denominator.sqf_part())
    for value in admissible:
        saturation = saturation.lcm(value.numer.sqf_part()).lcm(value.denom.sqf_part())
    return reduced, subst.embed_shape(saturation) * subst.h


def reduced_coefficients(profile, order):
    fractions, saturation = reduced_jet_fractions(profile, order)
    return [value.numerator for value in fractions], saturation


def singular_input(profile, order):
    equations, saturation = reduced_coefficients(profile, order)

    def coefficient_text(value):
        return (
            "("
            + "+".join(
                f"({c})" + (f"*al^{i}" if i else "") for i, c in enumerate(value.to_list()[::-1]) if c
            )
            + ")"
        )

    def polynomial_text(poly):
        return (
            "+".join(
                coefficient_text(value)
                + "".join(f"*{var}^{power}" for var, power in zip(("q", "h", "w"), exponents) if power)
                for exponents, value in poly.terms()
            )
            or "0"
        )

    modulus = profile.polynomials.domain.mod.to_list()[::-1]
    minpoly = "+".join(f"({c})*al^{i}" for i, c in enumerate(modulus) if c)
    return (
        f"ring R=(0,al),(q,h,w,zz),dp;\nminpoly={minpoly};\n"
        + "".join(f"poly f{i}={polynomial_text(p)};\n" for i, p in enumerate(equations, 2))
        + f"poly sat={polynomial_text(saturation)};\n"
        + "ideal gens="
        + ",".join(f"f{i}" for i in range(2, 2 + len(equations)))
        + ",zz*sat-1;\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", choices=("golden", "independent"), required=True)
    parser.add_argument("--order", type=int, default=6)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.order < 4:
        parser.error("--order must be at least four")
    args.output.write_text(singular_input(build_profile(args.profile), args.order))
