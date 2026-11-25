"""Construct real univariate tests for the two equal-index cycle obstructions.

Evaluate the leading fraction conditions at any rational pair of mass
fractions. Both the critical and fifth-power conditions require a common
nonreal root of two real polynomials. The script verifies three exact
examples and the degree bounds of the formulas with symbolic fractions.
"""

import sympy as sp
from sympy.polys.rings import ring

from rectangle_pilot import require


def cycle_polynomials(t, r, s):
    """Return squared potential, shared fifth-power, and denominator polynomials."""
    first, second = r-s*t, r+(1-s)*t
    return reciprocal_polynomials(t, first, second, 1, (1-r, r), (1-s, s))


def reciprocal_polynomials(t, first, second, row_difference, fast_weights, slow_weights):
    a, b = fast_weights
    y, x = slow_weights
    first_product = first*(first-row_difference)
    second_product = second*(second-row_difference)
    weight_square = a**2+b**2
    shift = (y**2*second_product*(weight_square*first-a**2*row_difference)
             -x**2*first_product*(weight_square*second-a**2*row_difference))
    difference = (4*a**2*b**2*first_product*second_product
                  *(x**4*first_product-y**4*second_product)-shift**2)
    potential = (difference**2
                 -16*a**2*b**2*y**4*first_product*second_product**2*shift**2)

    first_denominator = 4*a*b*y**2*shift*second_product
    second_denominator = 4*a*b*x**2*shift*first_product
    second_numerator = difference+2*shift**2
    first_sum, second_sum = 2*first-row_difference, 2*second-row_difference
    first_fifth = (first_sum**2-first_product)*first_denominator+first_sum*difference
    second_fifth = (second_sum**2-second_product)*second_denominator+second_sum*second_numerator
    first_weighted_sum = (a+b)*first-a*row_difference
    second_weighted_sum = (a+b)*second-a*row_difference
    # (z+v)(a*z+b*v) = a*z**2+b*v**2+(a+b)*z*v.
    # The last factor matters when the input weights are mass odds.
    first_difference = first_weighted_sum*first_denominator+(a+b)*difference
    second_difference = second_weighted_sum*second_denominator+(a+b)*second_numerator
    fifth = (x*second_product**2*first_fifth*second_difference
             +y*first_product**2*second_fifth*first_difference)
    return potential, fifth, t*first_product*second_product*shift


def equal_index_gcds(first_fraction, second_fraction):
    polynomials, t = ring("t", sp.QQ)
    fractions = [polynomials.ground_new(sp.QQ.convert(value)) for value in
                 (first_fraction, second_fraction)]
    potential, fifth, forbidden = cycle_polynomials(t, *fractions)

    def remove_forbidden(value):
        while value:
            common = value.gcd(forbidden)
            if common.degree() == 0:
                break
            value = value.exquo(common)
        return value

    potential = remove_forbidden(potential)
    fifth = remove_forbidden(fifth)
    return potential.gcd(potential.diff(t)), potential.gcd(fifth)


def verify_equal_index_polynomials():
    _, t, r, s = ring("t r s", sp.QQ)
    potential, fifth, _ = cycle_polynomials(t, r, s)
    require(potential.degree(t) == 12 and fifth.degree(t) == 17,
            "The two leading fraction equations have the stated degrees")

    _, amplitude = ring("t", sp.QQ)
    r, s = sp.QQ(2, 3), sp.QQ(3, 5)
    odds = reciprocal_polynomials(amplitude, r-s*amplitude, r+amplitude, 1+r, (1, r), (1, s))
    fractions = cycle_polynomials(amplitude*(1+s)/(1+r), r/(1+r), s/(1+s))
    require(all(first.monic() == second.monic() for first, second in zip(odds, fractions, strict=True)),
            "Normalizing the mass odds and rescaling the amplitude preserve the equations")

    for first, second in ((sp.Rational(1, 3), sp.Rational(1, 4)),
                          (sp.Rational(1, 6), sp.Rational(5, 8)),
                          (sp.Rational(1, 2), sp.Rational(4, 5))):
        critical, fifth = equal_index_gcds(first, second)
        require(critical.degree() < 2 and fifth.degree() < 2,
                f"Neither equal-index obstruction allows a nonreal root at {(first, second)}")
    print("Verified real-polynomial equal-index exclusions at three mass fraction pairs.")


if __name__ == "__main__":
    verify_equal_index_polynomials()
