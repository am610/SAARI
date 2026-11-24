"""Certify order-six exclusions at extrema of weighted affine-coordinate rates.

Use a fixed rational cocircular shape. The four stationarity quadratics come
from Cartesian triangle area jets. Reuse the independent homogeneous inertia
jets and verify an exact multiplication-matrix rank for each label.
"""

import sympy as sp

from configuration_pilot import CIRCLE_POINTS, VARIABLES, geometry, velocity_reduction
from macaulay_certificate import certify
from pair_rate_generic import homogeneous_chart, homogeneous_generators, unit_reference, weight_jet
from rectangle_pilot import require
from square_pilot import inertia_derivatives


def area_jets(positions, velocities, accelerations):
    """Return the signed affine minors and their first two derivatives."""
    areas, rates, second = [], [], []

    def determinant(left, right):
        return sp.expand(left[0]*right[1] - left[1]*right[0])

    for omitted in range(4):
        i, j, k = (index for index in range(4) if index != omitted)
        sign = (-1)**omitted
        left, right = positions[j]-positions[i], positions[k]-positions[i]
        left_rate, right_rate = velocities[j]-velocities[i], velocities[k]-velocities[i]
        left_acceleration = accelerations[j]-accelerations[i]
        right_acceleration = accelerations[k]-accelerations[i]
        areas.append(sign*determinant(left, right))
        rates.append(sign*(determinant(left_rate, right)+determinant(left, right_rate)))
        second.append(sign*(determinant(left_acceleration, right)+determinant(left, right_acceleration)
                            +2*determinant(left_rate, right_rate)))
    return tuple(map(sp.Matrix, (areas, rates, second)))


def stationarity_forms(masses, positions):
    velocities, direct, _ = velocity_reduction(masses, positions)
    kinetic = sum(mass*v.dot(v) for mass, v in zip(masses, velocities, strict=True))
    potential = -sp.Poly(direct[1], *VARIABLES).coeff_monomial(1)/2
    _, force = inertia_derivatives(masses, positions, [sp.zeros(2, 1)]*4)
    accelerations = tuple(kinetic*f/potential for f in force)
    areas, rates, second = area_jets(positions, velocities, accelerations)
    require(sum(areas) == 0 and sum((value*q for value, q in zip(areas, positions, strict=True)),
                                    sp.zeros(2, 1)) == sp.zeros(2, 1), "affine relation")
    area_norm = areas.dot(areas)
    area_norm_rate = 2*areas.dot(rates)
    area_norm_second = 2*(rates.dot(rates)+areas.dot(second))
    weight, weight_rate = weight_jet(masses, positions, velocities)
    denominator = weight*area_norm**2
    denominator_rate = weight_rate*area_norm**2 + 2*weight*area_norm*area_norm_rate
    forms = []
    for area, rate, acceleration in zip(areas, rates, second, strict=True):
        numerator = 2*area*rate*area_norm - area**2*area_norm_rate
        numerator_rate = 2*(rate**2 + area*acceleration)*area_norm - area**2*area_norm_second
        forms.append(sp.expand(denominator*numerator_rate - denominator_rate*numerator))
    require(sum(forms).expand() == 0, "rates sum to zero")
    return forms


def main():
    points = unit_reference(CIRCLE_POINTS)
    base_cases = (((1, 1, 1, 1), (71, 30, 93, 58)), ((1, 2, 3, 4), (67, 44, 51, 46)))
    for masses, determinants in base_cases:
        _, _, positions, _ = geometry(masses, points)
        _, *inertia = homogeneous_generators(masses, points)[0]
        forms = stationarity_forms(masses, positions)
        for label, (form, expected) in enumerate(zip(forms, determinants, strict=True), 1):
            generators = [homogeneous_chart(form, VARIABLES, 2, 0), *inertia]
            witness = certify(generators, VARIABLES[:-1], degree=8, prime=103)
            require(witness["matrix_shape"] == [165, 259] and witness["rank_mod_prime"] == 165
                    and witness["minor_determinant_mod_prime"] == expected, "affine-rate order-six rank")
            print(f"Masses {masses}, label {label}, rank 165 of 165 by 259, minor {expected} modulo 103")


if __name__ == "__main__":
    main()
