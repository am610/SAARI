"""Verify an exact order-six determinant at a squared-distance rate extremum.

Use the rational skew configuration and the reference pair 3,4. The
homogeneous rank calculation excludes every nonzero complex direction
satisfying the first six inertia tests and zero reference acceleration.
For a collinear base, also eliminate the axial velocity by its square
and verify the smaller matrix for each reference pair.
Run with the dependencies in requirements.txt.
"""

from itertools import combinations

import sympy as sp

from configuration_pilot import BASE_POINTS, CIRCLE_POINTS, VARIABLES, geometry, velocity_reduction
from gram_flow import asymmetric_weight_factors
from macaulay_certificate import certify
from normalized_flow import RATE_WEIGHT_PARAMETER
from rectangle_pilot import require
from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


def unit_reference(points):
    """Normalize the last pair by a rational similarity."""
    points = tuple(map(sp.Matrix, points))
    base = points[3]
    edge = points[2]-base
    square = edge.dot(edge)
    return tuple((offset.dot(edge)/square, sp.det(sp.Matrix.hstack(edge, offset))/square)
                 for offset in (point-base for point in points))


def homogeneous_chart(form, variables, degree, order):
    homogeneous = sp.Poly(form, *variables, domain=sp.QQ)
    require(all(sum(powers) == degree for powers, _ in homogeneous.terms()),
            "The rate-extremum form must be homogeneous")
    affine = sp.Poly(homogeneous.as_expr().subs(variables[-1], 1), *variables[:-1], domain=sp.QQ)
    return affine.clear_denoms()[1].primitive()[1], degree, order


def lift_homogeneous_chart(polynomial, variables, degree):
    return sum(coefficient*variables[-1]**(degree-sum(powers))
               *sp.prod(value**power for value, power in zip(variables[:-1], powers, strict=True))
               for powers, coefficient in polynomial.terms())


def weight_jet(masses, positions, velocities):
    """Return the inverse asymmetry weight and its physical time derivative."""
    jet = sp.Symbol("t")
    points = [point-positions[3]+jet*(velocity-velocities[3])
              for point, velocity in zip(positions[:3], velocities[:3], strict=True)]
    gram = tuple(tuple(left.dot(right) for right in points) for left in points)
    factors = asymmetric_weight_factors(gram)
    values = tuple(value.subs(jet, 0) for value in factors)
    slope = tuple(value.diff(jet).subs(jet, 0) for value in factors)
    require(all(value > 0 for value in values), "The weighted base must be asymmetric and noncollinear")
    total_mass = sum(masses)
    scaled_inertia = total_mass*sum(mass*q.dot(q) for mass, q in zip(masses, positions, strict=True))
    inertia_rate = 2*total_mass*sum(mass*q.dot(v) for mass, q, v in
                                   zip(masses, positions, velocities, strict=True))
    inverse_sum = sum(1/value for value in values)
    denominator = 1+RATE_WEIGHT_PARAMETER*scaled_inertia**2*inverse_sum
    denominator_rate = RATE_WEIGHT_PARAMETER*(2*scaled_inertia*inertia_rate*inverse_sum
                       -scaled_inertia**2*sum(rate/value**2 for rate, value in zip(slope, values, strict=True)))
    return denominator, denominator_rate


def weighted_stationarity(masses, positions, velocities, pair_acceleration):
    """Clear the denominator in the derivative of the weighted pair rate."""
    denominator, denominator_rate = weight_jet(masses, positions, velocities)
    pair_rate = (positions[2]-positions[3]).dot(velocities[2]-velocities[3])
    return denominator*pair_acceleration-pair_rate*denominator_rate


def homogeneous_generators(masses, points=BASE_POINTS, weighted=False):
    masses, _, positions, _ = geometry(masses, points)
    velocities, direct, reduction = velocity_reduction(masses, positions)
    series = position_taylor_coefficients(masses, positions, velocities, 6)
    derivatives = inertia_derivatives_from_taylor(masses, series)
    for value, expected in zip(derivatives[:len(direct)], direct, strict=True):
        check_zero(value-expected, "Independent Cartesian inertia derivative")
    kinetic = sum(mass*v.dot(v) for mass, v in zip(masses, velocities, strict=True))
    potential = -sp.Poly(direct[1], *VARIABLES).coeff_monomial(1)/2
    gravity = sp.Poly(kinetic/potential, *VARIABLES, domain=sp.QQ).as_expr()
    _, forces = inertia_derivatives(masses, positions, [sp.zeros(2, 1)]*4)
    separation = positions[2]-positions[3]
    relative_velocity = velocities[2]-velocities[3]
    radial_force = separation.dot(forces[2]-forces[3])
    check_zero(2*separation.dot(series[2][2]-series[3][2])-radial_force,
               "Independent reference-pair Taylor acceleration")
    pair_acceleration = relative_velocity.dot(relative_velocity)+gravity*radial_force
    if weighted:
        pair_acceleration = weighted_stationarity(masses, positions, velocities, pair_acceleration)

    generators = [homogeneous_chart(pair_acceleration, VARIABLES, 2, 0)]
    for order in (4, 5, 6):
        degree = order-2
        terms = []
        for powers, coefficient in sp.Poly(derivatives[order-1], *VARIABLES).terms():
            gap = degree-sum(powers)
            require(gap >= 0 and gap % 2 == 0, "Unexpected inertia derivative degree")
            monomial = sp.prod(var**power for var, power in zip(VARIABLES, powers, strict=True))
            terms.append(coefficient*monomial*gravity**(gap//2))
        generators.append(homogeneous_chart(sum(terms), VARIABLES, degree, order))
    return generators, reduction


def collinear_generators(points, masses):
    """Use the fourth equation to eliminate axial velocity squared."""
    generators, reduction = homogeneous_generators(masses, points)
    axial_indices = [i for i, j in enumerate(reduction["free_columns"]) if j % 2 == 0]
    require(len(axial_indices) == 1, "The collinear kernel must have one axial direction")
    axial_index, = axial_indices
    axial = VARIABLES[axial_index]
    transverse = tuple(value for value in VARIABLES if value != axial)
    forms = {}
    for polynomial, degree, order in generators:
        expression = lift_homogeneous_chart(polynomial, VARIABLES, degree)
        forms[order] = sp.Poly(expression, *VARIABLES, domain=sp.QQ)
    axial_coefficient = forms[4].coeff_monomial(axial**2)
    require(axial_coefficient != 0
            and all(powers[axial_index] in (0, 2) for powers in forms[4].monoms()),
            "The fourth equation must determine the axial square")
    axial_squared = -forms[4].as_expr().subs(axial, 0)/axial_coefficient
    forms[5] = forms[5].exquo(sp.Poly(axial, *VARIABLES, domain=sp.QQ))
    reduced = []
    for order, degree in ((0, 2), (5, 2), (6, 4)):
        terms = []
        for powers, coefficient in forms[order].terms():
            exponent = powers[axial_index]
            require(exponent % 2 == 0, "The collinear form has an unexpected axial power")
            transverse_powers = powers[:axial_index]+powers[axial_index+1:]
            monomial = sp.prod(value**power for value, power in zip(transverse, transverse_powers, strict=True))
            terms.append(coefficient*monomial*axial_squared**(exponent//2))
        reduced.append(homogeneous_chart(sum(terms), transverse, degree, order))
    return reduced, transverse


def main():
    for masses, expected in (((1, 1, 1, 1), 94), ((1, 2, 3, 4), 45)):
        generators, reduction = homogeneous_generators(masses)
        witness = certify(generators, VARIABLES[:-1], degree=8, prime=101)
        require(witness["matrix_shape"] == [165, 259]
                and witness["rank_mod_prime"] == 165
                and witness["minor_determinant_mod_prime"] == expected,
                "The rate-extremum determinant did not verify")
        print(f"Masses {masses}, velocity pivot {reduction['pivot_columns']}, "
              f"rank 165 of 165 by 259, minor {expected} modulo 101")
    for masses, expected in (((1, 1, 1, 1), 75), ((1, 2, 3, 4), 29)):
        generators, _ = homogeneous_generators(masses, unit_reference(CIRCLE_POINTS), weighted=True)
        witness = certify(generators, VARIABLES[:-1], degree=8, prime=103)
        require(witness["matrix_shape"] == [165, 259] and witness["rank_mod_prime"] == 165
                and witness["minor_determinant_mod_prime"] == expected,
                "The weighted rate determinant did not verify")
        print(f"Weighted rate, masses {masses}: rank 165 of 165 by 259, minor {expected} modulo 103")
    line = (0, 1, 3, 7)
    for (i, j), expected in zip(combinations(range(4), 2), (27, 45, 11, 46, 19, 35), strict=True):
        permutation = tuple(k for k in range(4) if k not in (i, j))+(i, j)
        points = tuple((sp.Rational(line[k]-line[j], line[i]-line[j]), 0) for k in permutation)
        generators, transverse = collinear_generators(points, (1,)*4)
        witness = certify(generators, transverse[:-1], degree=6, prime=101)
        require(witness["matrix_shape"] == [28, 36] and witness["rank_mod_prime"] == 28
                and witness["minor_determinant_mod_prime"] == expected,
                "The reduced collinear determinant did not verify")
        print(f"Collinear reference {i+1}{j+1}: rank 28 of 28 by 36, minor {expected} modulo 101")


if __name__ == "__main__":
    main()
