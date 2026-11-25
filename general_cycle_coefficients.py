"""Verify the explicit resonance and inertia coefficients of general 2:1 cycles.

Use symbolic fast mass root lambda, slow radius beta, and slow mass fraction
eta. The Newton recurrence takes place over Q(i), with inverse relations
reduced exactly. The checks cover both nonuniform resonance conditions
and the two extreme Laurent coefficients in the uniform fourth order.
"""

from itertools import product

import sympy as sp
from sympy.polys.rings import ring

from matched_binary_cycles import BinaryCycleSeries
from rectangle_pilot import require


def symbolic_unequal_index_series():
    field = sp.QQ.algebraic_field(sp.I)
    polynomials, C, q, qi, l, li, b, bi, e, ei, fi, ai, ti = ring(
        "C q qi lambda_root inverse_root beta inverse_beta eta inverse_eta "
        "inverse_complement inverse_fast_total inverse_total_factor", field, order="grevlex")
    one = polynomials.one
    imaginary = polynomials.ground_new(field.from_sympy(sp.I))
    fast_total = 1+l**2
    slow_total = b**3*fast_total/4
    relations = (q*qi-1, l*li-1, b*bi-1, e*ei-1, (1-e)*fi-1,
                 fast_total*ai-1, (4+b**3)*ti-1)
    groebner = sp.groebner([polynomial.as_expr() for polynomial in relations],
                           *(generator.as_expr() for generator in polynomials.gens),
                           domain=field, order="grevlex")
    reduction = tuple(polynomials.from_expr(value) for value in groebner)
    return BinaryCycleSeries(
        polynomials, reduction,
        ((one, l**2), (slow_total*(1-e), slow_total*e)),
        (ai, 4*bi**3*ai), (1+li**2, 4*bi**3*ai*ei*fi),
        fast_total*b**3*ti, b, bi, imaginary, l,
    )


def term_coefficient(value, center_power, amplitude_power):
    coefficients = {}
    for (center, q, inverse, *parameters), coefficient in value.items():
        if center == center_power and q-inverse == amplitude_power:
            key = (0, 0, 0, *parameters)
            coefficients[key] = coefficients.get(key, value.ring.domain.zero)+coefficient
    return value.ring(coefficients)


def verify_general_cycle_coefficients():
    series = symbolic_unequal_index_series()
    _, q, qi, l, _, b, _, eta, *_ = series.ring.gens
    imaginary = series.imaginary
    gravity = series.gravity
    slow_total = sum(series.masses[1])
    slow_reduced = series.reduced[1]
    for signs in product((-1, 1), repeat=2):
        uniform = signs == (1, 1)
        equations = series.constraints(signs, 4 if uniform else 3)
        opposite_first, opposite_second = (int(sign == -1) for sign in signs)
        resonance = -gravity*slow_reduced*series.inverse_reduced[0]*(
            3*q*(opposite_first+imaginary*l**5*opposite_second)
            + b**2*qi*(opposite_first-imaginary*l**3*opposite_second)
        )
        require(not series.reduce_laurent(equations["resonance 2"]-resonance),
                "The fast resonance fixes the amplitude square")
        third = equations["inertia 3"]
        require(all(center == 0 or (center == 1 and q_power == inverse_power)
                    for center, q_power, inverse_power, *_ in third),
                "The third-order coefficient of C is independent of q")
        expected_center = sp.Rational(7, 45)*gravity*slow_total*(
            (1-2*opposite_first*eta)+imaginary*l**5*(1-2*opposite_second*eta)
        )
        require(not series.reduce_laurent(term_coefficient(third, 1, 0)-expected_center),
                "The third-order center coefficient is the signed inverse-cube sum")
        if uniform:
            require(all((center == 0 and q_power-inverse_power in (-2, 0, 2))
                        or (center == 1 and q_power == inverse_power)
                        for center, q_power, inverse_power, *_ in third),
                    "With uniform signs the third-order inertia is quadratic in the squared amplitude")
            third_extremes = {
                2: -sp.Rational(7, 48)*gravity*slow_reduced*(1-imaginary*l**7),
                -2: -sp.Rational(31, 240)*gravity*slow_reduced*b**4*(1-imaginary*l**3),
            }
            for power, expected in third_extremes.items():
                require(not series.reduce_laurent(term_coefficient(third, 0, power)-expected),
                        f"The extreme third-order Laurent coefficient q^{power} is exact")
            fourth = equations["inertia 4"]
            require(all((center == 0 and abs(q_power-inverse_power) <= 3)
                        or (center == 1 and q_power == inverse_power)
                        for center, q_power, inverse_power, *_ in fourth),
                    "Fourth-order inertia has Laurent support in [-3,3] and a constant C coefficient")
            expected_extremes = {
                3: sp.Rational(11, 256)*gravity*slow_reduced*(2*eta-1)*(1+imaginary*l**9),
                -3: sp.Rational(13, 256)*gravity*slow_reduced*b**6*(2*eta-1)*(1-imaginary*l**3),
            }
            for power, expected in expected_extremes.items():
                require(not series.reduce_laurent(term_coefficient(fourth, 0, power)-expected),
                        f"The extreme fourth-order Laurent coefficient q^{power} is exact")
        print(f"Verified arbitrary positive mass coefficients for crossing signs {signs}.", flush=True)


if __name__ == "__main__":
    verify_general_cycle_coefficients()
