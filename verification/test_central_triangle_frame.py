"""Independent checks of the real mean velocity frame and its angular quotient."""

from pathlib import Path
import unittest

import sympy as sp

from central_triangle import H, MU, VARIABLES, A, T, W, P, Q, triangle_derivatives
from central_triangle_frame import FRAME, frame_generators, export_frame
from central_triangle_mass_elimination import export_continuation
from central_triangle_symbolic import RADICAL, RATIO_VARIABLES, polynomial_generators


class CentralTriangleFrameTests(unittest.TestCase):
    def test_positive_saturation_retains_every_physical_mass_and_nonzero_mean(self):
        script, data = export_frame(Path("central_triangle_symbolic_equations.json"),
                                    polynomial_mass=True, saturate=True)
        rho = sp.Symbol("rho", positive=True)
        factor = sp.sympify(data["saturation_factor"], locals={"mu": MU, "b": FRAME[2], "c": FRAME[3]})
        positive = factor.subs(FRAME[2]**2+FRAME[3]**2, rho**2)
        self.assertTrue(positive.is_positive)
        self.assertIn("z*(b^2+c^2)*m*(m+3)*(3*m+h)-1", script)
        self.assertFalse(data["all_positive_masses_proved"])

    def test_mass_continuation_preserves_the_original_generators_and_proof_scope(self):
        script, data = export_continuation(Path("central_triangle_frame_mass_modular.json"),
                                           Path("central_triangle_symbolic_order_ten.json"))
        self.assertIn("ideal G=std(B,ideal(f9,f10))", script)
        self.assertTrue(data["incremental_basis_input_verified"])
        self.assertFalse(data["all_positive_masses_proved"])
        self.assertFalse(data["modular_output_is_characteristic_zero_proof"])

    def test_fourth_equation_is_the_exact_orientation_independent_circle(self):
        expressions, records = frame_generators(Path("central_triangle_symbolic_equations.json"))
        X, Y, b, c, w = FRAME
        index = next(i for i, record in enumerate(records) if record["inertia_derivative_order"] == 4)
        record = records[index]
        alpha = 3*(3*MU+H)
        beta = (MU+3)*(9*MU+9+2*H)/MU
        gamma = 9*(MU+3)
        multiplier = sp.Rational(record["frame_constant_multiplier"])*sp.Rational(record["source_constant_multiplier"])*MU**record["source_mass_power"]
        expected = multiplier*(alpha*(X*X+Y*Y)+2*gamma*X+beta)
        self.assertEqual(sp.cancel(expressions[index].subs(RADICAL, H)-expected, extension=H), 0)

    def test_nontrivial_mean_angle_matches_the_previous_exact_chart(self):
        source, _ = polynomial_generators(Path("central_triangle_symbolic_equations.json"))
        transformed, records = frame_generators(Path("central_triangle_symbolic_equations.json"))
        X, Y, b, c, w = FRAME
        u0, v0, r0, w0, p0 = RATIO_VARIABLES
        mass = sp.Rational(4, 5)
        rho, ct, st = sp.Rational(1, 7), sp.Rational(3, 5), sp.Rational(4, 5)
        x, y, omega = sp.Rational(2, 9), -sp.Rational(1, 6), sp.Rational(3, 8)
        a, t, p, q = rho*(x*ct+y*st), rho*(y*ct-x*st), rho*ct, rho*st
        frame_values = {X: x, Y: y, b: rho*(4*ct**3-3*ct), c: rho*(3*st-4*st**3), w: omega, MU: mass, RADICAL: H}
        old_values = {u0: a/p, v0: t/p, r0: q/p, w0: omega, p0: p, MU: mass, RADICAL: H}
        for old, new, record in zip(source, transformed, records):
            factor = 1 if record["inertia_derivative_order"] == 2 else ct**2
            expected = sp.Rational(record["frame_constant_multiplier"])*factor*old.subs(old_values)
            self.assertEqual(sp.simplify(new.subs(frame_values)-expected), 0)

    def test_vertical_mean_is_included_without_dividing_by_its_horizontal_component(self):
        transformed, records = frame_generators(Path("central_triangle_symbolic_equations.json"))
        X, Y, b, c, w = FRAME
        mass = sp.Rational(3, 2)
        rho, x, y, omega = sp.Rational(1, 7), sp.Rational(2, 9), -sp.Rational(1, 6), sp.Rational(3, 8)
        derivatives = [sp.Poly(value.as_expr(), W, A, T, P, Q, extension=H) for value in triangle_derivatives(mass, 8)]
        energy = derivatives[1]
        values = {A: rho*y, T: -rho*x, P: 0, Q: rho, W: omega}
        frame_values = {X: x, Y: y, b: 0, c: -rho, w: omega, MU: mass, RADICAL: H}
        for polynomial, record in zip(transformed, records):
            order = record["inertia_derivative_order"]
            physical = derivatives[order-1] if order == 2 else derivatives[order-1].rem(energy)
            divisor = 1 if order == 2 else rho**2
            multiplier = (sp.Rational(record["frame_constant_multiplier"])*sp.Rational(record["source_constant_multiplier"])
                          *mass**record["source_mass_power"])
            expected = multiplier*physical.as_expr().subs(values)/divisor
            self.assertEqual(sp.simplify(polynomial.subs(frame_values)-expected), 0)


if __name__ == "__main__":
    unittest.main()
