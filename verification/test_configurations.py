"""Independent controls for general mass and shape calculations."""

import unittest

import sympy as sp

from configuration_pilot import (BASE_POINTS, CIRCLE_POINTS, VARIABLES, cleared_kernel,
                                 geometry, velocity_reduction)
from square_pilot import inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


class GeneralConfigurationTests(unittest.TestCase):
    def test_unequal_mass_complete_velocity_kernel_and_independent_dynamics(self):
        masses, _, positions, radii = geometry((1, 2, 3, 4), CIRCLE_POINTS)
        velocities, pair_derivatives, record = velocity_reduction(masses, positions)
        self.assertEqual(record["full_centered_velocity_dimension"], 6)
        self.assertEqual(record["linear_kernel_dimension"], 4)
        self.assertTrue(all(radius > 0 and radius.is_Rational for radius in radii))
        self.assertEqual(sum((mass * velocity for mass, velocity in zip(masses, velocities)), sp.zeros(2, 1)),
                         sp.zeros(2, 1))
        direct = inertia_derivatives_from_taylor(
            masses, position_taylor_coefficients(masses, positions, velocities, 5))
        for first, second in zip(pair_derivatives, direct):
            self.assertEqual(sp.Poly(first - second, *VARIABLES), sp.Poly(0, *VARIABLES))
        self.assertEqual(direct[0], 0)
        self.assertEqual(direct[2], 0)

    def test_changing_pivot_keeps_the_complete_same_kernel(self):
        masses, _, positions, _ = geometry((1, 1, 1, 1), BASE_POINTS)
        _, _, record = velocity_reduction(masses, positions)
        linear = sp.Matrix([[sp.Rational(value) for value in row] for row in record["linear_constraint_matrix"]])
        first, _ = cleared_kernel(linear, (0, 1))
        candidates = ((i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) != (0, 1))
        pair = next(pair for pair in candidates if linear[:, pair].det() != 0)
        second, _ = cleared_kernel(linear, pair)
        self.assertEqual(sp.Matrix.hstack(first, second).rank(), 4)
        self.assertEqual(linear * second, sp.zeros(2, 4))

    def test_central_rank_case_is_retained_separately(self):
        linear = sp.Matrix([[1, 2, 3, 4, 5, 6], [2, 4, 6, 8, 10, 12]])
        with self.assertRaises(ValueError):
            cleared_kernel(linear)

    def test_nonpositive_masses_and_collisions_are_rejected(self):
        for masses, points in (((1, 0, 1, 1), BASE_POINTS), ((1, -1, 1, 1), BASE_POINTS),
                               ((1, 1, 1, 1), ((0, 0), (0, 0), (1, 0), (2, 0)))):
            with self.assertRaises(ValueError):
                geometry(masses, points)


if __name__ == "__main__":
    unittest.main()
