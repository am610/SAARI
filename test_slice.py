"""Check the saved symbolic slice against independently fixed shapes."""

import copy
import json
from pathlib import Path
import unittest

import sympy as sp

from parallelogram_gram import VARIABLES as GRAM_VARIABLES, gram_derivatives
from parallelogram_slice import K, VARIABLES
from parallelogram_slice_interval import load_equations, verify_certificate


class SymbolicSliceTests(unittest.TestCase):
    def test_symbolic_equations_at_two_independent_fixed_shapes(self):
        data, _ = load_equations(Path("parallelogram_slice_equations.json"))
        c, d, _, _ = VARIABLES
        omega, sigma, _, _ = GRAM_VARIABLES
        for parameter in (sp.Rational(7, 4), sp.Rational(2)):
            direct, geometry = gram_derivatives(sp.Rational(1, 4), parameter, 8)
            rotation = list(map(sp.Rational, geometry["rotation_basis"]))
            tangent = list(map(sp.Rational, geometry["shape_tangent"]))
            replacements = {c: omega*rotation[2]+sigma*tangent[2], d: omega*rotation[3]+sigma*tangent[3]}
            for record, expected in zip(data["derivatives"], direct):
                terms = {}
                for term in record["terms"]:
                    numerator, denominator = [sp.Poly.from_list(list(map(sp.Rational, term[side])), K)
                                              for side in ("numerator", "denominator")]
                    terms[tuple(term["powers"])] = numerator.eval(parameter)/denominator.eval(parameter)
                actual = sp.Poly.from_dict(terms, VARIABLES).as_expr().subs(replacements, simultaneous=True)
                self.assertTrue(sp.Poly(sp.expand(actual-expected), *GRAM_VARIABLES).is_zero)

    def test_exact_interval_certificate_and_scope(self):
        data = json.loads(Path("parallelogram_slice_interval_certificate.json").read_text())
        self.assertTrue(verify_certificate(data, Path("parallelogram_slice_equations.json")))
        for key, value in (("closed_k_interval", ["3/2", "5/2"]), ("entire_slice_exclusion_proved", True)):
            tampered = copy.deepcopy(data)
            tampered[key] = value
            with self.assertRaises(ArithmeticError):
                verify_certificate(tampered, Path("parallelogram_slice_equations.json"))


if __name__ == "__main__":
    unittest.main()
