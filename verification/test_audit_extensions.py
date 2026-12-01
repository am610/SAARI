"""Unit tests for central equal-mass rank lift, Gram/normalized flows, tie monotonicity, and Singular audit logs."""

from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import unittest

from flint import arb, ctx

import balanced_tie_exclusion
import central_equal_mass
import gram_flow
import normalized_flow
import single_repeated_tie_exclusion


ROOT = Path(__file__).resolve().parent
AUDIT_DIR = ROOT / "audit"


class AuditExtensionsTests(unittest.TestCase):
    def test_central_equal_mass_certificate_and_pure_power_span(self):
        expected = json.loads((ROOT / "central_equal_mass_certificate.json").read_text())
        actual = central_equal_mass.certify()
        self.assertEqual(actual, expected)

    def test_gram_flow_certificate(self):
        expected = json.loads((ROOT / "gram_flow_certificate.json").read_text())
        actual = gram_flow.audit()
        self.assertEqual(actual, expected)

    def test_normalized_flow_identities_and_bezout_bounds(self):
        flow = normalized_flow.build_flow(symbolic_masses=True)
        flow.verify()
        normalized_flow.verify_pair_rates_with_taylor(flow)
        normalized_flow.verify_surface_degree_bound(flow)

    def test_balanced_and_single_repeated_tie_monotonicity_and_handoffs(self):
        with ctx.workprec(256):
            cube_root_two = arb(2).root(3)
            endpoint = arb(1) / 20
            small_box = (
                arb(endpoint / 2, endpoint / 2),
                arb("1.586", "0.002"),
                arb("1.00315", "0.00315"),
            )
            balanced_tie_exclusion.verify_tie_monotonicity_and_handoffs(cube_root_two, small_box)

            constants = (5 * cube_root_two / 2, 2 * cube_root_two**2)
            near_bounds = single_repeated_tie_exclusion.near_equal_certified_bounds()
            self.assertEqual(len(near_bounds), 3)
            single_repeated_tie_exclusion.verify_tie_monotonicity_across_compact_domain(constants)

    def test_committed_doubled_and_triple_mass_singular_audit_files(self):
        expected_stems = [
            *(f"doubled_mass_elimination_{tag}" for tag in ("mm", "mp", "pm", "pp")),
            *(
                f"triple_mass_elimination_{mode}_{tag}"
                for mode in ("fast_equal", "slow_equal")
                for tag in ("mm", "mp", "pm", "pp")
            ),
        ]
        singular_bin = shutil.which("Singular")
        for stem in expected_stems:
            sing_path = AUDIT_DIR / f"{stem}.sing"
            log_path = AUDIT_DIR / f"{stem}.log"
            self.assertTrue(sing_path.is_file(), f"Missing {sing_path}")
            self.assertTrue(log_path.is_file(), f"Missing {log_path}")
            source = sing_path.read_text()
            recorded = log_path.read_text().strip()
            self.assertIn("Verified", recorded)
            if singular_bin is not None:
                res = subprocess.run(
                    [singular_bin, "-q"],
                    input=source,
                    text=True,
                    capture_output=True,
                    check=True,
                )
                self.assertEqual(res.stdout.strip(), recorded)
                self.assertEqual(res.stderr, "")


if __name__ == "__main__":
    unittest.main()
