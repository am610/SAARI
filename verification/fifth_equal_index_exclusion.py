"""Exclude an equal-frequency pole on any nonrigid four-body orbit curve.

Use the isolated mass odds and signed pole from the leading equations.
A tie with a different partition restricts the total-mass ratio to
roots of an explicit polynomial. Check those ratios and the ratios
that repeat a mass across the two pairs. The fourth- and fifth-order
inertia equations rule out a real center at every candidate.
"""

from itertools import product

from flint import acb, acb_poly, arb, ctx
import sympy as sp

from fifth_equal_index_projection import signed_leading_reciprocals, verify_fifth_equal_index_projection
from one_equal_cycle import verify_one_equal_cycle
from rectangle_pilot import require
from triple_equal_index_elimination import equal_index_inertia_for_pairs, evaluate, quadratic_resultant


def unit_masses(odds):
    return 1/(1+odds), odds/(1+odds)


def invariant_total_candidates(r, s, equal_first=False):
    """Enclose all positive cube roots of the pair-total ratio at a mixed tie."""
    first_masses, second_masses = map(unit_masses, (r, s))
    first_product = first_masses[0]*first_masses[1]
    second_product = second_masses[0]*second_masses[1]
    unit = acb_poly([1])
    total = acb_poly([0, 0, 0, 1])
    equal_invariant = acb_poly([acb(first_product), 0, 0, 0, 0, acb(second_product)])**3
    allowed_first = (0,) if equal_first else (0, 1)
    for i, j in product(allowed_first, (0, 1)):
        a, b, c, d = map(acb, (first_masses[i], first_masses[1-i], second_masses[j], second_masses[1-j]))
        fast_total, slow_total = a*unit+c*total, b*unit+d*total
        fast_cube = a**3*c**3*total**3*slow_total
        slow_cube = b**3*d**3*total**3*fast_total
        difference = equal_invariant*fast_total*slow_total-fast_cube-slow_cube
        # Norm of J_E - A - B - (5/2) A*tau - 2 A*tau**2, with tau**3=2 B/A.
        # A and B are the pair-value cubes with their common denominator cleared.
        elimination = (4*difference**3-120*difference*fast_cube*slow_cube
                       -125*fast_cube**2*slow_cube-128*fast_cube*slow_cube**2)
        roots = elimination.roots(tol=1e-20, maxprec=1024)
        require(len(roots) == elimination.degree() == 63, "Every root of the invariant norm is enclosed")
        positive = [root.real for root in roots if root.imag.contains(0) and not root.real < 0]
        require(len(positive) == 2 and all(value > 0 for value in positive),
                "Exactly two positive total-ratio candidates survive per orientation")
        yield from positive


def exclude_real_center(r, s, t, roots, radius, use_fifth):
    first_masses = unit_masses(r)
    second_masses = tuple(radius**3*mass for mass in unit_masses(s))
    masses = first_masses, second_masses
    amplitudes = acb(-1-r), -acb(1+s)*t
    zero, one = acb_poly(), acb_poly([1])
    third, center_term, sum_term = [equal_index_inertia_for_pairs(
        masses, amplitudes, roots, center, amplitude_sum, 3)[2][0]
        for center, amplitude_sum in ((zero, zero), (one, zero), (zero, one))]
    center_term -= third
    sum_term -= third
    require(not sum_term.contains(0), "Third inertia determines the first resonant sum")
    center = acb_poly([0, 1])
    fast_sum = acb_poly([-third/sum_term, -center_term/sum_term])
    remainder = equal_index_inertia_for_pairs(masses, amplitudes, roots, center, fast_sum,
                                                5 if use_fifth else 4)
    fourth = remainder[3]
    test = remainder[4] if use_fifth else fourth
    require(fourth.degree() <= 2 and test.degree() <= 2,
            "The two center conditions are at most quadratic")
    first = [fourth[i].real for i in range(3)]
    second = [test[i].real if use_fifth else test[i].imag for i in range(3)]
    require(not quadratic_resultant(first, second).contains(0),
            "The higher inertia coefficients have no common real center")


def exclude_two_unequal_pairs(r, s, t, roots):
    for radius in invariant_total_candidates(r, s):
        exclude_real_center(r, s, t, roots, radius, use_fifth=False)
    for left, right in product(unit_masses(r), unit_masses(s)):
        exclude_real_center(r, s, t, roots, (left/right).root(3), use_fifth=False)
    print("Excluded eight mixed ties and four cross-pair repetitions with unequal internal pairs.", flush=True)


def exclude_one_equal_pair():
    factor, equations, variable = verify_one_equal_cycle()
    parameter = factor.gens[0]
    linear, = (value for value in sp.subresultants(*equations, variable) if sp.degree(value, variable) == 1)
    leading, constant = [sp.Poly(value, parameter) for value in sp.Poly(linear, variable).all_coeffs()]
    intervals = factor.intervals(inf=0, sup=sp.Rational(1, 2), eps=sp.Rational(1, 10**95))
    ((lower, upper), _), = intervals
    fraction = arb(str(lower)).union(arb(str(upper)))
    denominator = evaluate(leading, fraction)
    require(not denominator.contains(0), "The leading ratio follows from a linear subresultant")
    ratio_squared = -evaluate(constant, fraction)/denominator
    require(ratio_squared < 0, "The normalized leading ratio is purely imaginary")
    r, s = arb(1), fraction/(1-fraction)
    t = acb(0, (1-fraction)*(-ratio_squared).sqrt())
    roots, = signed_leading_reciprocals(r, s, t)
    for radius in invariant_total_candidates(r, s, equal_first=True):
        exclude_real_center(r, s, t, roots, radius, use_fifth=True)
    print("Excluded all four mixed ties when a bounded pair has equal masses.", flush=True)


def verify_fifth_equal_index_exclusion():
    candidates = verify_fifth_equal_index_projection()
    with ctx.workprec(1024):
        exclude_two_unequal_pairs(*candidates)
        exclude_one_equal_pair()


if __name__ == "__main__":
    verify_fifth_equal_index_exclusion()
