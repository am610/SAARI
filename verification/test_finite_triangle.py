import unittest

from central_equal_mass import collinear_geometry_certificate, isosceles_geometry_certificate
from central_neighborhoods import verify_hessian_signatures
import finite_triangle_golden_audit
import finite_triangle_independent_audit
import finite_triangle_jets


class FiniteTriangleAndHessianTests(unittest.TestCase):
    def test_finite_triangle_leading_profiles_and_jets(self):
        finite_triangle_jets.verify_clearing_identities()
        finite_triangle_jets.verify_cubic_root_profile()
        finite_triangle_jets.verify_golden_profile()
        finite_triangle_jets.verify_independent_profile()

    def test_finite_triangle_golden_audit(self):
        finite_triangle_golden_audit.main()

    def test_finite_triangle_independent_audit(self):
        finite_triangle_independent_audit.main()

    def test_central_hessian_interval_signatures(self):
        col_signs, kite_signs = verify_hessian_signatures(
            collinear_geometry_certificate(),
            isosceles_geometry_certificate(),
        )
        self.assertEqual(col_signs, ("+", "+", "-", "-"))
        self.assertEqual(kite_signs, ("+", "+", "+", "-"))


if __name__ == "__main__":
    unittest.main()
