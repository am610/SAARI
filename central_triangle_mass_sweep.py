"""Modular diagnostics across central mass ratios inside Phi=0.

Nonmembership of the selected positive polynomial is unresolved. It is
not a characteristic zero real velocity candidate. Every sampled mass
has its own exact equations, script, prime guards and complete output.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from time import perf_counter

import sympy as sp

from central_triangle import CRITICAL_MASS, derivative_records, initial_identity, triangle_derivatives
from central_triangle_search import export_search
from rectangle_pilot import require


DEFAULT_MASSES = ("39/50", "4/5", "5/6", "9/10", "1", "101/100", "11/10", "3/2", "2", "3", "5", "10")
PRIMES = (101, 103, 113, 127, 137)


def mass_label(mass):
    return str(mass).replace("/", "_")


def run_case(mass, directory, identity, timeout=60):
    require(mass.is_Rational and mass > CRITICAL_MASS, "This sweep requires rational masses above the exact transition")
    executable = shutil.which("Singular")
    require(executable is not None, "Install Singular to run modular mass diagnostics")
    result = {"central_mass": str(mass), "diagnostic_only": True,
              "characteristic_zero_exclusion_proved": False, "real_velocity_candidate_established": False, "attempts": []}
    for order in (8, 10):
        started = perf_counter()
        derivatives = triangle_derivatives(mass, order)
        equations = {"schema": 1, "identity": identity, "central_mass": str(mass),
                     "critical_semidefinite_kernel": False, "scope": "Exact derivative equations for this mass ratio",
                     "equations_only_certificate": True, "computed_through_order": order,
                     "derivatives": derivative_records(derivatives)}
        stem = f"mu_{mass_label(mass)}_order_{order}"
        equations_path = directory/(stem+".json")
        equations_path.write_text(json.dumps(equations, indent=2)+"\n")
        for prime in PRIMES:
            try:
                script, metadata = export_search(equations_path, order, prime, "std")
            except ArithmeticError as exc:
                result["attempts"].append({"order": order, "prime": prime, "status": "rejected_bad_reduction", "reason": str(exc)})
                continue
            script_path = directory/(stem+f"_p{prime}.sing")
            script_path.write_text(script)
            attempt = {"order": order, "prime": prime, "script": str(script_path),
                       "script_sha256": hashlib.sha256(script.encode()).hexdigest(),
                       "equations": str(equations_path), "equations_sha256": metadata["source_sha256"]}
            try:
                completed = subprocess.run([executable, "-q", str(script_path)], capture_output=True, text=True, timeout=timeout)
                failed = completed.returncode != 0 or re.search(r"^\s*\?", completed.stdout, flags=re.M) is not None
                complete = "SEARCH_COMPLETED" in completed.stdout
                found = complete and not failed and re.search(r"POSITIVE_REMAINDER\s+0(?:\s|$)", completed.stdout) is not None
                attempt.update(status="cas_error" if failed else "incomplete_calculation" if not complete else "modular_obstruction_found" if found else "unresolved_modular_obstruction",
                               stdout=completed.stdout, stderr=completed.stderr, exit_code=completed.returncode,
                               positive_obstruction_remainder_zero=found, elapsed_seconds=round(perf_counter()-started, 3))
            except subprocess.TimeoutExpired as exc:
                found = False
                attempt.update(status="timeout", timeout_seconds=timeout,
                               partial_stdout=(exc.stdout or b"").decode() if isinstance(exc.stdout, bytes) else exc.stdout or "")
            result["attempts"].append(attempt)
            if found:
                result.update(status="modular_obstruction_found", first_successful_order=order, successful_prime=prime)
                return result
            # An ordinary nonzero remainder merits higher derivative tests;
            # a CAS error or timeout can still be checked with another prime.
            if attempt["status"] == "unresolved_modular_obstruction":
                break
    result["status"] = "unresolved_diagnostic"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--masses", nargs="+", default=DEFAULT_MASSES)
    parser.add_argument("--directory", type=Path, default=Path("audit/central_triangle_mass_sweep"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_mass_sweep.json"))
    parser.add_argument("--timeout", type=float, default=60)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    data = {"schema": 1, "scope": "Modular diagnostics for the listed positive central masses above the transition",
            "critical_mass": str(CRITICAL_MASS), "all_positive_masses_proved": False,
            "modular_diagnostics_are_proofs": False, "cases": []}
    identity = initial_identity()
    for mass in map(sp.Rational, args.masses):
        case = run_case(mass, args.directory, identity, args.timeout)
        data["cases"].append(case)
        args.output.write_text(json.dumps(data, indent=2)+"\n")
        print(f"mu={mass}: {case['status']}, order={case.get('first_successful_order')}, prime={case.get('successful_prime')}", flush=True)


if __name__ == "__main__":
    main()
