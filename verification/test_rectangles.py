"""Controls for rectangle generalization and the symbolic parameter domain."""

import unittest

import sympy as sp

from rectangle_family import B, C, P, Q, T, analyze_rectangle, feasible_roots, pythagorean_rectangle
from rectangle_symbolic import U, family_derivatives, polynomial_no_root_certificate
from rectangle_exceptions import modular_resultant_certificate
from rectangle_global import fixed_pseudo_remainder, physical_factor_record
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


class RectangleFamilyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = analyze_rectangle(3, 4)
        cls.swapped = analyze_rectangle(4, 3)

    def test_all_velocity_branches_and_zero_charts_are_included(self):
        self.assertEqual(self.original["status"], "excluded")
        self.assertEqual(set(self.original["branches"]), {"p_zero", "q_zero", "linear_factor_zero"})
        for branch in self.original["branches"].values():
            self.assertEqual(branch["b_zero_chart"]["status"], "excluded")
        self.assertEqual(len(self.original["branches"]["p_zero"]["ratio_chart"]["feasible_sixth_roots"]), 0)
        self.assertEqual(len(self.original["branches"]["q_zero"]["ratio_chart"]["feasible_sixth_roots"]), 2)

    def test_exchanging_axes_exchanges_the_two_zero_mode_branches(self):
        self.assertEqual(self.swapped["status"], "excluded")
        self.assertEqual(self.original["by_order"], self.swapped["by_order"])
        for first, second in (("p_zero", "q_zero"), ("q_zero", "p_zero")):
            self.assertEqual(self.original["branches"][first]["by_order"],
                             self.swapped["branches"][second]["by_order"])

    def test_geometry_domain_and_pythagorean_parameter(self):
        self.assertEqual(pythagorean_rectangle("1/2"), (3, 4))
        self.assertEqual(pythagorean_rectangle("1/3"), (4, 3))
        for sides in ((0, 1), (-3, 4), (1, 1), (1, 2)):
            with self.assertRaises(ValueError):
                analyze_rectangle(*sides)
        for parameter in ("0", "1", "-1/2"):
            with self.assertRaises(ValueError):
                pythagorean_rectangle(parameter)

    def test_zero_polynomial_does_not_mean_no_feasible_roots(self):
        self.assertIsNone(feasible_roots(sp.Poly(0, T), sp.Integer(1), sp.Integer(1)))


class SymbolicRectangleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.derivatives = family_derivatives()

    def test_symbolic_force_matches_independent_taylor_calculations(self):
        # Two shapes and nontrivial rational velocities test all coefficients
        # in the separate exact force implementations through order eight.
        for parameter in (sp.Rational(1, 2), sp.Rational(3, 5)):
            x, y = 1 - parameter**2, 2 * parameter
            positions = [sp.Matrix(point) for point in [(x, y), (-x, y), (-x, -y), (x, -y)]]
            velocities = [sp.Matrix([B * Y + P * X * Y / (x * y),
                                     C * X + Q * X * Y / (x * y)]) for X, Y in positions]
            coefficients = position_taylor_coefficients([1] * 4, positions, velocities, 8)
            direct = inertia_derivatives_from_taylor([1] * 4, coefficients)
            for symbolic, independent in zip(self.derivatives, direct):
                self.assertEqual(sp.Poly(symbolic.subs(U, parameter) - independent, B, C, P, Q),
                                 sp.Poly(0, B, C, P, Q))

    def test_closed_interval_certificate_rejects_interior_and_endpoint_roots(self):
        lower, upper = sp.Rational(49, 100), sp.Rational(51, 100)
        certificate = polynomial_no_root_certificate(U**2 + 1, lower, upper)
        self.assertEqual(certificate["mobius_sign_changes"], 0)
        for polynomial in (U - sp.Rational(1, 2), U - lower, U - upper):
            with self.assertRaises(ArithmeticError):
                polynomial_no_root_certificate(polynomial, lower, upper)

    def test_both_zero_modes_through_order_ten_against_independent_dynamics(self):
        parameter = sp.Rational(1, 2)
        x, y = 1 - parameter**2, 2 * parameter
        positions = [sp.Matrix(point) for point in [(x, y), (-x, y), (-x, -y), (x, -y)]]
        for zero_mode in (P, Q):
            with self.subTest(zero_mode=zero_mode):
                symbolic = family_derivatives(10, zero_mode=zero_mode)
                velocities = [sp.Matrix([B * Y + P * X * Y / (x * y),
                                         C * X + Q * X * Y / (x * y)]).subs(zero_mode, 0)
                              for X, Y in positions]
                independent = inertia_derivatives_from_taylor(
                    [1] * 4, position_taylor_coefficients([1] * 4, positions, velocities, 10))
                for first, second in zip(symbolic, independent):
                    self.assertEqual(sp.Poly(first.subs(U, parameter) - second, B, C, P, Q),
                                     sp.Poly(0, B, C, P, Q))

    def test_modular_resultant_rejects_a_genuine_common_parameter(self):
        t = sp.Symbol("t")
        first, second = t - U, t**2 + 1
        with self.assertRaises(ArithmeticError):
            modular_resultant_certificate(first, second, sp.Poly(U**2 + 1, U))
        proof = modular_resultant_certificate(first, second, sp.Poly(U**2 + 2, U))
        self.assertEqual(proof["velocity_degrees"], [1, 2])


class GlobalCertificateTests(unittest.TestCase):
    def test_fixed_pseudodivision_matches_independent_field_remainder(self):
        t = sp.Symbol("t")
        domain = sp.QQ.poly_ring(U)
        polynomial = sp.Poly(t**5 + U * t**3 + 2 * t + 1, t, domain=domain)
        divisor = sp.Poly((U + 2) * t**2 + U * t + 1, t, domain=domain)
        result = fixed_pseudo_remainder(polynomial, divisor, 8)
        field_domain = sp.QQ.frac_field(U)
        expected = sp.Poly((U + 2)**7 * polynomial.as_expr(), t, domain=field_domain).rem(
            sp.Poly(divisor.as_expr(), t, domain=field_domain))
        self.assertEqual(sp.Poly(result.as_expr() - expected.as_expr(), t, domain=field_domain),
                         sp.Poly(0, t, domain=field_domain))
        with self.assertRaises(ArithmeticError):
            fixed_pseudo_remainder(polynomial, divisor, 4)

    def test_physical_factor_classification_rejects_an_unhandled_shape(self):
        quartic = U**4 - 2 * U**3 + 2 * U**2 + 2 * U + 1
        factors = physical_factor_record(sp.Poly((U**2 + 2 * U - 1)**2 * quartic, U))
        self.assertEqual({item["category"] for item in factors},
                         {"square", "no_root_in_open_physical_domain"})
        with self.assertRaises(ArithmeticError):
            physical_factor_record(sp.Poly(2 * U - 1, U))


if __name__ == "__main__":
    unittest.main()
