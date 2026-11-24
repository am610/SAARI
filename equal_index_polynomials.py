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
    a, b = 1-r, r
    x, y = s, 1-s
    first, second = r-s*t, r+y*t
    first_product = first*(first-1)
    second_product = second*(second-1)
    weight_square = a**2+b**2
    shift = (y**2*second_product*(weight_square*first-a**2)
             -x**2*first_product*(weight_square*second-a**2))
    difference = (4*a**2*b**2*first_product*second_product
                  *(x**4*first_product-y**4*second_product)-shift**2)
    potential = (difference**2
                 -16*a**2*b**2*y**4*first_product*second_product**2*shift**2)

    first_denominator = 4*a*b*y**2*shift*second_product
    second_denominator = 4*a*b*x**2*shift*first_product
    second_numerator = difference+2*shift**2
    first_sum, second_sum = 2*first-1, 2*second-1
    first_fifth = (first_sum**2-first_product)*first_denominator+first_sum*difference
    second_fifth = (second_sum**2-second_product)*second_denominator+second_sum*second_numerator
    first_difference = (first-a)*first_denominator+difference
    second_difference = (second-a)*second_denominator+second_numerator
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

    for first, second in ((sp.Rational(1, 3), sp.Rational(1, 4)),
                          (sp.Rational(1, 6), sp.Rational(5, 8)),
                          (sp.Rational(1, 2), sp.Rational(4, 5))):
        critical, fifth = equal_index_gcds(first, second)
        require(critical.degree() < 2 and fifth.degree() < 2,
                f"Neither equal-index obstruction allows a nonreal root at {(first, second)}")
    print("Verified real-polynomial equal-index exclusions at three mass fraction pairs.")


if __name__ == "__main__":
    verify_equal_index_polynomials()
