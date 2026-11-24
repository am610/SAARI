"""Certify the unequal-index exclusions at masses (1, 1, 1, 4).

Run the exact Laurent series in both frequency orderings and all four
crossing sign cases. The extreme Laurent coefficients certify that the
sample exclusions persist on the triple-mass parameter line. When the
slow pair is equal and both rows alternate, use the reality of the
limiting center inertia instead of the order-three equation.
"""

from itertools import product

import sympy as sp
from sympy.polys.rings import ring

from matched_binary_cycles import BinaryCycleSeries, to_polynomial
from rectangle_pilot import require


def triple_sample(fast_equal):
    masses = ((1, 1), (1, 4)) if fast_equal else ((1, 4), (1, 1))
    totals = tuple(map(sum, masses))
    radius = sp.root(sp.Rational(4*totals[1], totals[0]), 3)
    field = sp.QQ.algebraic_field(sp.I, radius)
    polynomials, _, q, inverse_q = ring("C q qi", field, order="grevlex")
    one = polynomials.one
    radius_polynomial = polynomials.ground_new(field.from_sympy(radius))
    return BinaryCycleSeries(
        polynomials,
        (q*inverse_q-1,),
        tuple(tuple(mass*one for mass in pair) for pair in masses),
        tuple(one/total for total in totals),
        tuple(total*one/(a*b) for (a, b), total in zip(masses, totals, strict=True)),
        (totals[0]*totals[1])*one/sum(totals),
        radius_polynomial,
        one/radius_polynomial,
        polynomials.ground_new(field.from_sympy(sp.I)),
        (1 if fast_equal else 2)*one,
    )


def verify_real_center(equations, q):
    require(not equations["inertia 3"], "The alternating equal pair has even Laurent series")
    resonance, support = to_polynomial(equations["resonance 2"], q)
    require(support == (-1, 1) and not resonance.nth(1),
            "The resonance determines a nonzero amplitude square")
    fourth = equations["inertia 4"]
    require(max(power for power, _, _ in fourth) == 1, "Fourth-order inertia is affine in the center")
    center = sp.Symbol("C", real=True)
    field = fourth.ring.domain
    shift = -min(j-k for _, j, k in fourth)
    polynomial = sum(field.to_sympy(coefficient)*center**i*q**(j-k+shift)
                     for (i, j, k), coefficient in fourth.items())
    resultant = sp.Poly(sp.resultant(resonance.as_expr(), polynomial, q), center, domain=field)
    conjugate = sp.Poly(sp.conjugate(resultant.as_expr()), center, domain=field)
    require(resultant.degree() == 2 and resultant.gcd(conjugate).degree() == 0,
            "The possible center values exclude real C")


def verify_triple_mass_cycles():
    variable = sp.Symbol("q")
    for fast_equal in (True, False):
        series = triple_sample(fast_equal)
        polynomials = series.ring
        center, q, inverse_q = polynomials.gens
        for signs in product((-1, 1), repeat=2):
            equations = series.constraints(signs)
            if not fast_equal and signs == (-1, -1):
                verify_real_center(equations, variable)
                continue

            third = equations["inertia 3"]
            center_terms = {powers for powers in third if powers[0]}
            require(center_terms == {(1, 0, 0)}, "Third-order inertia is affine in the center")
            linear = polynomials.ground_new(third[1, 0, 0])
            center_value = -(third-linear*center)/linear
            common = None
            for name in ("resonance 2", "inertia 4", "inertia 5"):
                substituted = series.reduce_laurent(sum(
                    polynomials.ground_new(coefficient)*center_value**i*q**j*inverse_q**k
                    for (i, j, k), coefficient in equations[name].items()
                ))
                if not substituted:
                    continue
                polynomial, support = to_polynomial(substituted, variable)
                if common is None:
                    if signs == (1, 1):
                        degree = 3 if fast_equal else 2
                        require(name == "inertia 4" and support == (-degree, degree),
                                "Fourth-order inertia has the full Laurent support at the sample")
                    else:
                        require(name == "resonance 2" and support == (-1, 1),
                                "Second-order resonance bounds the amplitude support at the sample")
                common = polynomial if common is None else common.gcd(polynomial)
            require(common is not None and common.degree() == 0,
                    f"No sample cycle for fast_equal={fast_equal} and signs={signs}")
    print("Verified all eight unequal-index cycle exclusions at masses (1, 1, 1, 4).")


if __name__ == "__main__":
    verify_triple_mass_cycles()
