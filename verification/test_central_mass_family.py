"""Controls for symbolic mass specialization and modular mass diagnostics."""

import copy
import hashlib
import json
from pathlib import Path
import re
import tempfile
import unittest

import sympy as sp

from central_triangle import H, MU, VARIABLES, A, T, W, P, Q, triangle_derivatives
from central_triangle_search import export_search, singular_coefficient
from central_triangle_symbolic import RADICAL, RATIO_VARIABLES, export_family, polynomial_generators
from taylor_dynamics import inertia_derivatives_from_taylor, position_taylor_coefficients


class CentralMassFamilyTests(unittest.TestCase):
    def test_ninth_and_tenth_symbolic_equations_match_fixed_mass_dynamics(self):
        data = json.loads(Path("central_triangle_symbolic_order_ten.json").read_text())
        mass = sp.Rational(3, 2)
        expected = triangle_derivatives(mass, 10)
        for record in data["derivatives"]:
            n = record["inertia_derivative_order"]
            if n < 9:
                continue
            terms = {tuple(term["powers"]): sp.sympify(term["coefficient"], locals={"mu": MU}).subs(MU, mass)
                     for term in record["terms"]}
            actual = sp.Poly.from_dict(terms, VARIABLES, extension=H)
            self.assertTrue((actual-sp.Poly(expected[n-1].as_expr(), *VARIABLES, extension=H)).is_zero)

    def test_symbolic_equations_specialize_to_three_independent_masses(self):
        data = json.loads(Path("central_triangle_symbolic_equations.json").read_text())
        for mass in (sp.Rational(4, 5), sp.Rational(3, 2), sp.Rational(2)):
            expected = triangle_derivatives(mass, 8)
            for record, derivative in zip(data["derivatives"], expected):
                terms = {tuple(term["powers"]): sp.sympify(term["coefficient"], locals={"mu": MU}).subs(MU, mass)
                         for term in record["terms"]}
                specialized = sp.Poly.from_dict(terms, VARIABLES, extension=H)
                self.assertTrue((specialized-sp.Poly(derivative.as_expr(), *VARIABLES, extension=H)).is_zero)

    def test_unequal_mass_dynamics_against_independent_cartesian_series(self):
        mass = sp.Rational(4, 5)
        points = [sp.Matrix(point) for point in ((1, 0), (-sp.Rational(1, 2), H/2),
                                                (-sp.Rational(1, 2), -H/2), (0, 0))]
        values = {A: sp.Rational(1, 7), T: -sp.Rational(1, 5), W: sp.Rational(2, 3),
                  P: sp.Rational(1, 11), Q: -sp.Rational(1, 13)}
        matrix = sp.Matrix([[values[A], values[T]-values[W]], [values[T]+values[W], -values[A]]])
        mean = sp.Matrix([values[P], values[Q]])
        velocities = [matrix*point+mean for point in points[:3]]+[-3*mean/mass]
        direct = inertia_derivatives_from_taylor([1, 1, 1, mass], position_taylor_coefficients(
            [1, 1, 1, mass], points, velocities, 6))
        for first, second in zip(triangle_derivatives(mass, 6), direct):
            self.assertEqual(sp.simplify(first.as_expr().subs(values)-second), 0)

    def test_family_polynomials_match_fixed_mass_export_with_recorded_scales(self):
        mass = sp.Rational(4, 5)
        expressions, records = polynomial_generators(Path("central_triangle_symbolic_equations.json"))
        script, metadata = export_search(Path("audit/central_triangle_mass_sweep/mu_4_5_order_8.json"))
        body = script.split("ideal I=", 1)[1].split(";", 1)[0]
        local = dict(zip(("u", "v", "r", "w", "p"), RATIO_VARIABLES))
        for symbolic, record, fixed in zip(expressions, records, body.split(",\n")):
            fixed = re.sub(r"number\((-?\d+)\)", r"(\1)", fixed).replace("^", "**")
            expected = sp.sympify(fixed, locals={**local, "h": H})
            scale = sp.Rational(record["constant_multiplier"])*mass**record["cleared_mass_power"]
            actual = symbolic.subs({MU: mass, RADICAL: H})
            self.assertTrue(sp.Poly(actual-scale*expected, *RATIO_VARIABLES, extension=H).is_zero)
        self.assertEqual(metadata["central_mass"], "4/5")

    def test_nontrivial_mass_denominators_are_not_discarded(self):
        data = json.loads(Path("central_triangle_symbolic_equations.json").read_text())
        tampered = copy.deepcopy(data)
        term = next(term for record in tampered["derivatives"] if record["inertia_derivative_order"] == 8
                    for term in record["terms"] if term["powers"] == [0, 0, 0, 6, 0])
        term["coefficient"] = "1/(mu-1)"
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/"equations.json"
            path.write_text(json.dumps(tampered))
            with self.assertRaises(ArithmeticError):
                polynomial_generators(path)

    def test_bad_modular_primes_are_guarded(self):
        with self.assertRaises(ArithmeticError):
            export_search(Path("audit/central_triangle_mass_sweep/mu_101_100_order_8.json"), prime=101)
        script, metadata = export_search(Path("audit/central_triangle_mass_sweep/mu_101_100_order_8.json"), prime=103)
        self.assertEqual(metadata["central_mass"], "101/100")
        self.assertIn("(103,h)", script)
        with self.assertRaises(ArithmeticError):
            singular_coefficient(sp.Rational(1, 101), 101)

    def test_sweep_and_cover_export_do_not_claim_unrun_global_results(self):
        data = json.loads(Path("central_triangle_mass_sweep.json").read_text())
        self.assertFalse(data["all_positive_masses_proved"])
        self.assertFalse(data["modular_diagnostics_are_proofs"])
        for case in data["cases"]:
            self.assertFalse(case["characteristic_zero_exclusion_proved"])
            self.assertFalse(case["real_velocity_candidate_established"])
            for attempt in case["attempts"]:
                if "script" in attempt:
                    self.assertEqual(hashlib.sha256(Path(attempt["script"]).read_bytes()).hexdigest(), attempt["script_sha256"])
        script, result = export_family(Path("central_triangle_symbolic_equations.json"), cover=True)
        self.assertIn('"nonnull",ideal(m)', script)
        self.assertIn("h^2-3", script)
        self.assertFalse(result["all_positive_masses_proved"])


if __name__ == "__main__":
    unittest.main()
