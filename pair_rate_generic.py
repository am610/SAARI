"""Verify an exact order-six determinant at a squared-distance rate extremum.

Use the rational skew configuration and the reference pair 3,4. The
homogeneous rank calculation excludes every nonzero complex direction
satisfying the first six inertia tests and zero reference acceleration.
Run with the dependencies in requirements.txt.
"""

import sympy as sp

from configuration_pilot import BASE_POINTS, VARIABLES, geometry, velocity_reduction
from macaulay_certificate import certify
from rectangle_pilot import require
from square_pilot import check_zero, inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


def homogeneous_generators(masses):
    masses, _, positions, _ = geometry(masses, BASE_POINTS)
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

    def chart(form, degree, order):
        homogeneous = sp.Poly(form, *VARIABLES, domain=sp.QQ)
        require(all(sum(powers) == degree for powers, _ in homogeneous.terms()),
                "The rate-extremum form must be homogeneous")
        affine = sp.Poly(homogeneous.as_expr().subs(VARIABLES[-1], 1), *VARIABLES[:-1], domain=sp.QQ)
        return affine.clear_denoms()[1].primitive()[1], degree, order

    generators = [chart(pair_acceleration, 2, 0)]
    for order in (4, 5, 6):
        degree = order-2
        terms = []
        for powers, coefficient in sp.Poly(derivatives[order-1], *VARIABLES).terms():
            gap = degree-sum(powers)
            require(gap >= 0 and gap % 2 == 0, "Unexpected inertia derivative degree")
            monomial = sp.prod(var**power for var, power in zip(VARIABLES, powers, strict=True))
            terms.append(coefficient*monomial*gravity**(gap//2))
        generators.append(chart(sum(terms), degree, order))
    return generators, reduction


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


if __name__ == "__main__":
    main()
