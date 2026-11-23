"""Independent controls for the search within the genuine Phi=0 family."""

import json
from pathlib import Path
import unittest

import sympy as sp

from central_triangle import (H, MU, CRITICAL_MASS, VARIABLES, A, T, W, P, Q,
                              initial_identity, triangle_derivatives)
from central_triangle_exception import build_certificate, radical_interval
from central_triangle_reversing import build_certificate as reversing_certificate
from central_triangle_search import export_search
from central_triangle_global import build_certificate as global_certificate
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


class ExceptionalTriangleTests(unittest.TestCase):
    def test_complete_identity_and_genuine_mass_transition(self):
        data = initial_identity()
        determinant = sp.sympify(data["block_determinant"], locals={"mu": MU})
        self.assertTrue(sp.simplify(determinant.subs(MU, sp.Rational(1, 2))).is_positive)
        self.assertEqual(sp.simplify(determinant.subs(MU, CRITICAL_MASS)), 0)
        self.assertTrue(sp.simplify(determinant.subs(MU, 1)).is_negative)
        self.assertTrue(data["lies_in_general_Phi_zero"])
        self.assertFalse(data["all_positive_central_masses_proved"])

    def test_exact_derivatives_against_independent_cartesian_series(self):
        points = [sp.Matrix(point) for point in ((1, 0), (-sp.Rational(1, 2), H/2),
                                                (-sp.Rational(1, 2), -H/2), (0, 0))]
        values = {A: sp.Rational(1, 7), T: -sp.Rational(1, 5), W: sp.Rational(2, 3),
                  P: sp.Rational(1, 11), Q: -sp.Rational(1, 13)}
        matrix = sp.Matrix([[values[A], values[T]-values[W]], [values[T]+values[W], -values[A]]])
        mean = sp.Matrix([values[P], values[Q]])
        velocities = [matrix*point+mean for point in points[:3]]+[-3*mean]
        direct = inertia_derivatives_from_taylor([1]*4, position_taylor_coefficients([1]*4, points, velocities, 6))
        symbolic = triangle_derivatives(1, 6)
        for first, second in zip(symbolic, direct):
            self.assertEqual(sp.simplify(first.as_expr().subs(values)-second), 0)

    def test_rigid_rotation_survives_every_computed_order(self):
        for derivative in triangle_derivatives(1, 10):
            polynomial = sp.Poly(derivative.as_expr().subs({A: 0, T: 0, P: 0, Q: 0}), W, extension=H)
            self.assertTrue(polynomial.rem(sp.Poly(W*W-1-1/H, W, extension=H)).is_zero)

    def test_critical_endpoint_is_settled_without_claiming_equal_masses(self):
        data = build_certificate()
        self.assertTrue(data["stated_mass_interval_complete"])
        self.assertFalse(data["equal_mass_case_proved"])
        self.assertLess(sp.Rational(data["critical_discriminant_bound"]["upper"]), 0)
        self.assertGreater(sp.Rational(radical_interval(sp.Integer(162)-45*H)["lower"]), 0)

    def test_reversing_sector_and_seventh_order_controls_are_exact(self):
        data = reversing_certificate(Path("central_triangle_certificate.json"))
        self.assertEqual(data["nonrigid_reversing_velocities_excluded_through"], 8)
        self.assertFalse(data["all_centered_velocities_proved"])
        controls = data["seventh_order_nonrigid_controls"]
        self.assertTrue(controls["first_seven_derivatives_zero"])
        self.assertTrue(controls["eighth_derivative_nonzero"])
        self.assertGreater(sp.Rational(controls["discriminant_positive_bound"]["lower"]), 0)

    def test_modular_search_never_upgrades_scope(self):
        script, data = export_search(Path("central_triangle_certificate.json"), prime=101)
        self.assertIn("minpoly=h^2-3", script)
        self.assertIn("POSITIVE_REMAINDER", script)
        self.assertFalse(data["all_centered_velocities_proved"])
        self.assertFalse(data["modular_output_is_proof"])
        with self.assertRaises(ArithmeticError):
            export_search(Path("central_triangle_certificate.json"), prime=13)

    def test_completed_exact_global_basis_has_the_correct_input_and_scope(self):
        data = global_certificate()
        self.assertTrue(data["all_centered_velocities_proved"])
        self.assertTrue(data["seven_conditions_insufficient"])
        self.assertFalse(data["all_shapes_and_masses_proved"])
        self.assertEqual(data["derivative_order"], 8)
        self.assertEqual({entry["method"] for entry in data["saved_exact_runs"] if entry["derivative_order"] == 8},
                         {"std", "slimgb"})
        self.assertEqual(data["positive_obstruction"], "r**2+1")


if __name__ == "__main__":
    unittest.main()
