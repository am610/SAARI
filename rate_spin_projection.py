"""Verify the spin-free order-six determinant for the rate-extremum equations.

Use the exact Cartesian generators, then check the six projected forms
on three homogeneous shape-velocity coordinates. The weighted calculations
use the asymmetric cocircular base. Run with requirements.txt.
"""

import sympy as sp

from configuration_pilot import BASE_POINTS, CIRCLE_POINTS, VARIABLES, geometry, velocity_reduction
from macaulay_certificate import certify
from pair_rate_generic import homogeneous_generators, lift_homogeneous_chart, unit_reference
from rectangle_pilot import require
from spin_projection import SHAPE, OMEGA, projected_generators, spin_basis


def projected_rate_forms(masses, points, weighted):
    generators, reduction = homogeneous_generators(masses, points, weighted=weighted)
    masses, _, positions, _ = geometry(masses, points)
    velocities, _, _ = velocity_reduction(masses, positions, reduction["pivot_columns"])
    transform, _ = spin_basis(masses, positions, velocities)
    substitution = dict(zip(VARIABLES, transform*sp.Matrix((*SHAPE, OMEGA)), strict=True))
    forms = {}
    for polynomial, degree, label in generators:
        homogeneous = lift_homogeneous_chart(polynomial, VARIABLES, degree)
        forms[label] = sp.Poly(homogeneous.subs(substitution, simultaneous=True), OMEGA,
                               domain=sp.QQ.poly_ring(*SHAPE))
    return projected_generators(forms[4], [(forms[0], 2, 0), (forms[5], 3, 5), (forms[6], 4, 6)])


def main():
    circle = unit_reference(CIRCLE_POINTS)
    cases = (((1,)*4, BASE_POINTS, False, 101, 87),
             ((1,)*4, circle, True, 103, 45),
             ((1, 2, 3, 4), circle, True, 103, 9))
    for masses, points, weighted, prime, expected in cases:
        generators = projected_rate_forms(masses, points, weighted)
        witness = certify(generators, SHAPE[:-1], degree=8, prime=prime)
        require(witness["matrix_shape"] == [45, 53] and witness["rank_mod_prime"] == 45
                and witness["minor_determinant_mod_prime"] == expected,
                "The projected rate determinant did not verify")
        print(f"Masses {masses}, weighted={weighted}: rank 45 of 45 by 53, minor {expected} modulo {prime}")


if __name__ == "__main__":
    main()
