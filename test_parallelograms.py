"""Controls for the characteristic zero lift and complete velocity reduction."""

import unittest

import numpy as np
import sympy as sp

from macaulay_certificate import certify, certify_with_primes, macaulay_matrix, modular_row_rank, verify_saved
from parallelogram_gram import SIGNS, VARIABLES as GRAM_VARIABLES, chart, gram_derivatives
from parallelogram_pilot import normalized_geometry, velocity_reduction
from parallelogram_generic import evaluated_basis
from rectangle_family import B, C, P, Q
from rectangle_symbolic import U as SHAPE, family_derivatives
from square_pilot import inertia_derivatives
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


class MacaulayCertificateTests(unittest.TestCase):
    def test_selected_minor_agrees_with_independent_small_determinant(self):
        matrix = np.array([[0, 2, 4, 0, 3], [3, 1, 5, 4, 6], [0, 0, 2, 1, 7]], dtype=np.int64)
        rank, columns, determinant = modular_row_rank(matrix, 101)
        self.assertEqual(rank, 3)
        expected = int(sp.Matrix(matrix[:, columns].tolist()).det()) % 101
        self.assertEqual(determinant, expected)

    def test_singular_matrix_has_no_full_row_minor(self):
        matrix = np.array([[1, 2, 3], [2, 4, 6]], dtype=np.int64)
        rank, _, determinant = modular_row_rank(matrix, 101)
        self.assertEqual(rank, 1)
        self.assertIsNone(determinant)

    def test_affine_unit_modulo_prime_does_not_falsely_lift(self):
        x = sp.Symbol("x")
        # Modulo 101 this becomes the constant -1. Over the rationals it has
        # the genuine root 1/101. Fixed homogenization preserves that case.
        polynomial = sp.Poly(101 * x - 1, x)
        certificate = certify([(polynomial, 1, 1)], (x,), degree=2, prime=101)
        self.assertEqual(certificate["status"], "unresolved")
        self.assertLess(certificate["rank_mod_prime"], certificate["matrix_shape"][0])

    def test_true_integer_unit_certificate_and_saved_replay(self):
        x = sp.Symbol("x")
        certificate = certify([(sp.Poly(x, x), 1, 1), (sp.Poly(101 * x - 1, x), 1, 2)],
                              (x,), degree=2, prime=101)
        self.assertEqual(certificate["status"], "excluded")
        self.assertTrue(verify_saved(certificate))
        certificate["minor_determinant_mod_prime"] = 0
        with self.assertRaises(ArithmeticError):
            verify_saved(certificate)

    def test_rational_coefficients_must_be_cleared_explicitly(self):
        x = sp.Symbol("x")
        with self.assertRaises(ArithmeticError):
            macaulay_matrix([(sp.Poly(x / 2 + 1, x), 1)], (x,), 2, 101)

    def test_bad_prime_is_retried_without_discarding_a_physical_case(self):
        x = sp.Symbol("x")
        generators = [(sp.Poly(101 * x, x), 1, 1), (sp.Poly(101 * x - 1, x), 1, 2)]
        certificate, trials = certify_with_primes(generators, (x,), 2, (101, 103))
        self.assertEqual([trial["rank"] for trial in trials], [2, 3])
        self.assertEqual(certificate["status"], "excluded")
        self.assertEqual(certificate["modular_prime"], 103)
        self.assertTrue(verify_saved(certificate))


class ParallelogramVelocityTests(unittest.TestCase):
    def test_all_six_velocities_and_two_free_alternating_modes_are_retained(self):
        U, V, points, radii = normalized_geometry(28, 8, 15)
        velocities, _, record = velocity_reduction(U, V, points)
        self.assertEqual(record["full_centered_velocity_dimension"], 6)
        self.assertEqual(record["linear_kernel_dimension"], 4)
        first, _ = inertia_derivatives([1] * 4, points, velocities)
        self.assertEqual(sp.expand(first[0]), 0)
        self.assertEqual(sp.expand(first[2]), 0)
        symbols = set().union(*(value.free_symbols for value in velocities))
        self.assertEqual({str(value) for value in symbols}, {"omega", "sigma", "p", "q"})
        self.assertTrue(all(radius.is_Rational for radius in radii))

    def test_degenerate_geometries_and_square_are_separate_cases(self):
        for geometry in ((0, 1, 2), (1, 1, 0), (1, 0, 1), (1, 1, 1)):
            with self.assertRaises(ValueError):
                normalized_geometry(*geometry)

    def test_analytic_basis_matches_a_second_independent_geometry(self):
        U, V, positions, _ = normalized_geometry(33, 42, 40)
        _, _, record = velocity_reduction(U, V, positions)
        linear, rotation, tangent = evaluated_basis(V[0], V[1])
        self.assertEqual(linear, sp.Matrix([[sp.Rational(value) for value in row]
                                          for row in record["linear_constraint_matrix"]]))
        self.assertEqual(rotation, sp.Matrix([sp.Rational(value) for value in record["rotation_vector"]]))
        self.assertEqual(tangent, sp.Matrix([sp.Rational(value) for value in record["canonical_cofactor_tangent"]]))


class RhombusDynamicsTests(unittest.TestCase):
    def test_axis_geometry_matches_independent_newtonian_series(self):
        parameter = sp.Rational(1, 2)
        x, y = 1 - parameter**2, 2 * parameter
        positions = [sp.Matrix(point) for point in ((x, 0), (-x, 0), (0, y), (0, -y))]
        velocities = [sp.Matrix([B * point[1], C * point[0]])
                      + (1 if i < 2 else -1) * sp.Matrix([P, Q]) for i, point in enumerate(positions)]
        direct = inertia_derivatives_from_taylor(
            [1] * 4, position_taylor_coefficients([1] * 4, positions, velocities, 8))
        symbolic = family_derivatives(8, geometry="rhombus")
        for first, second in zip(symbolic, direct):
            self.assertEqual(sp.Poly(first.subs(SHAPE, parameter) - second, B, C, P, Q),
                             sp.Poly(0, B, C, P, Q))

    def test_zero_mode_rhombus_through_order_ten(self):
        parameter = sp.Rational(1, 2)
        x, y = 1 - parameter**2, 2 * parameter
        positions = [sp.Matrix(point) for point in ((x, 0), (-x, 0), (0, y), (0, -y))]
        velocities = [sp.Matrix([B * point[1], C * point[0]])
                      + (1 if i < 2 else -1) * sp.Matrix([0, Q]) for i, point in enumerate(positions)]
        direct = inertia_derivatives_from_taylor(
            [1] * 4, position_taylor_coefficients([1] * 4, positions, velocities, 10))
        symbolic = family_derivatives(10, zero_mode=P, geometry="rhombus")
        for first, second in zip(symbolic, direct):
            self.assertEqual(sp.Poly(first.subs(SHAPE, parameter) - second, B, C, P, Q),
                             sp.Poly(0, B, C, P, Q))


class ObliqueMetricTests(unittest.TestCase):
    def test_irrational_height_matches_independent_cartesian_dynamics(self):
        derivatives, record = gram_derivatives(sp.Rational(1, 4), 2, order=6)
        omega, sigma, p, q = GRAM_VARIABLES
        metric = sp.Matrix([[sp.Rational(value) for value in row] for row in record["gram_metric"]])
        transform = sp.Matrix([[1, metric[0, 1]], [0, sp.sqrt(metric.det())]])
        self.assertFalse(transform[1, 1].is_Rational)
        rotation = sp.Matrix([sp.Rational(value) for value in record["rotation_basis"]])
        tangent = sp.Matrix([sp.Rational(value) for value in record["shape_tangent"]])
        modes = omega * rotation + sigma * tangent
        positions = [transform * sp.Matrix([first, second]) for first, second in SIGNS]
        velocities = [transform * sp.Matrix([first * modes[0] + second * modes[2] + first * second * p,
                                             first * modes[1] + second * modes[3] + first * second * q])
                      for first, second in SIGNS]
        direct = inertia_derivatives_from_taylor(
            [1] * 4, position_taylor_coefficients([1] * 4, positions, velocities, 6))
        for first, second in zip(derivatives, direct):
            self.assertEqual(sp.Poly(first - second, *GRAM_VARIABLES), sp.Poly(0, *GRAM_VARIABLES))

    def test_chart_domain_and_square_are_retained(self):
        for s, k in ((1, 3), (0, 1), (sp.Rational(1, 2), sp.Rational(3, 2))):
            with self.assertRaises(ValueError):
                chart(s, k)
        # The square lies at irrational k=1+sqrt(2), outside this rational
        # pilot's input set. Rectangles and rhombi have separate global proofs.
        _, _, b, plus, minus, metric = chart(0, 2)
        self.assertEqual(metric[0, 1], 0)
        self.assertEqual(plus, minus)
        self.assertEqual(b, sp.Rational(3, 4))


if __name__ == "__main__":
    unittest.main()
