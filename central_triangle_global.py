"""Exact CAS exclusion at the equal mass triangle and center geometry.

The saved runs use two exact characteristic zero standard basis algorithms.
Fast verification checks provenance, the completed transcripts, rigid
controls, and independent polynomial consistency. Full standard basis
replay is available with --recompute. A transformation witness for a proof
assistant is not supplied by these transcripts.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

import sympy as sp

from central_triangle import H, VARIABLES, A, T, W, P, Q
from central_triangle_search import export_search
from rectangle_pilot import require


RUNS = ((8, "std", "audit/central_triangle_exact_order_eight_std"),
        (8, "slimgb", "audit/central_triangle_exact_order_eight_slimgb"),
        (10, "slimgb", "audit/central_triangle_exact_order_ten"))
EXPECTED = ("p", "3*w2+(-h-3)", "r2+1", "vr-u", "ur+v", "u2+v2")


def ideal_text(script):
    return script.split("ideal I=", 1)[1].split(";", 1)[0]


def build_certificate(equations_path=Path("central_triangle_certificate.json")):
    data = json.loads(equations_path.read_text())
    variables = sp.symbols("u v r w p", real=True)
    u, v, r, w, p = variables
    basis = (p, 3*w*w-H-3, r*r+1, v*r-u, u*r+v, u*u+v*v)
    groebner = sp.groebner(basis, *variables, extension=H)
    recorded = []
    for order, method, stem in RUNS:
        script_path, output_path = Path(stem+".sing"), Path(stem+".log")
        script, output = script_path.read_text(), output_path.read_text()
        expected_script, _ = export_search(equations_path, order, 0, method)
        require(re.sub(r"\s+", "", ideal_text(script)) == re.sub(r"\s+", "", ideal_text(expected_script)),
                "The completed CAS input does not match the exact Newtonian equations")
        require("minpoly=h^2-3;" in script and "=(0,h)," in script
                and f"ideal G={method}(I);" in script,
                "The completed run is not the specified exact characteristic zero algorithm")
        actual = tuple(re.findall(r"^G\[\d+\]=(.*)$", output, flags=re.M))
        require(actual == EXPECTED and "?" not in output,
                "The saved exact CAS output lacks the completed expected basis")
        timer = re.search(r"SECONDS\s+(\d+)\s+BASIS", output)
        require(timer is not None, "The saved CAS output lacks its completion marker")
        for polynomial in ideal_text(script).split(",\n"):
            expression = re.sub(r"number\((-?\d+)\)", r"(\1)", polynomial).replace("^", "**")
            expression = sp.sympify(expression, locals={**dict(zip(("u", "v", "r", "w", "p"), variables)), "h": H})
            require(groebner.reduce(expression)[1] == 0,
                    "An independently reconstructed input generator does not reduce to zero")
        recorded.append({"derivative_order": order, "method": method, "characteristic": 0,
                         "script": str(script_path), "script_sha256": hashlib.sha256(script_path.read_bytes()).hexdigest(),
                         "output": str(output_path), "output_sha256": hashlib.sha256(output_path.read_bytes()).hexdigest(),
                         "reported_cpu_seconds": int(timer.group(1)), "completed_basis_matches": True,
                         "input_polynomial_consistency_checked_independently": True})
    for record in data["derivatives"]:
        expression = sum(sp.sympify(term["coefficient"])*sp.prod(variable**power for variable, power in
                         zip(VARIABLES, term["powers"])) for term in record["terms"])
        rigid = sp.Poly(sp.sympify(expression).subs({A: 0, T: 0, P: 0, Q: 0}), W, extension=H)
        require(rigid.rem(sp.Poly(W*W-1-1/H, W, extension=H)).is_zero,
                "The full derivative system rejects its exact rigid rotation control")
    return {"schema": 1,
            "scope": "Four identical positive masses at an equilateral triangle and its center, every centered real planar velocity",
            "source_equations": equations_path.name, "source_sha256": hashlib.sha256(equations_path.read_bytes()).hexdigest(),
            "proof_type": "Completed exact characteristic zero standard basis computations, with saved inputs and outputs",
            "all_centered_velocities_proved": True,
            "conclusion": "The first eight inertia conditions force circular rigid rotation",
            "derivative_order": 8, "rigid_controls_verified_through": 10,
            "lies_in_general_Phi_zero": True, "all_shapes_and_masses_proved": False,
            "seven_conditions_insufficient": True,
            "seventh_order_controls": "central_triangle_reversing_certificate.json",
            "exact_coefficient_field": "Q(sqrt(3))", "exact_basis_in_u_v_r_omega_p": [str(value) for value in basis],
            "positive_obstruction": "r**2+1", "saved_exact_runs": recorded,
            "coverage_argument": [
                "Every centered velocity is retained before I_prime removes the trace",
                "The third condition is dependent at this central configuration",
                "When p=q=0, the fourth identity forces a=t=0, and the second fixes the rigid angular speed",
                "Every remaining real mean velocity can be rotated by a triangle symmetry so that p is nonzero",
                "Substitute a=u*p, t=v*p, q=r*p, retain the second equation, and divide its higher derivative remainders by p**2",
                "Every nonrigid real candidate would give a real common zero of this exact transformed ideal",
                "The completed characteristic zero basis contains r**2+1, which has no real zero",
            ],
            "fast_verification_scope": "Provenance, completed exact transcripts, independent input to basis consistency, and rigid controls",
            "full_standard_basis_replay": "python3 central_triangle_global.py --recompute",
            "independent_transformation_witness_saved": False,
            "independent_transformation_witness_saved_scope": "The original u,v,r,omega,p chart",
            "alternative_real_frame_witness_certificate": "central_triangle_frame_audit_certificate.json",
            "formalization_status": "Original chart multipliers are not saved. The alternative real frame has a separate arithmetic witness verifier. Lean formalization remains unfinished"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_certificate.json"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_global_certificate.json"))
    parser.add_argument("--recompute", action="store_true")
    args = parser.parse_args()
    if args.recompute:
        executable = shutil.which("Singular")
        require(executable is not None, "Install Singular to replay the exact standard basis calculation")
        result = subprocess.run([executable, "-q", RUNS[0][2]+".sing"], text=True, capture_output=True, timeout=3600)
        require(result.returncode == 0 and "POSITIVE_REMAINDER\n0" in result.stdout and "?" not in result.stdout,
                "The full exact replay did not reproduce the positive polynomial obstruction")
        print("PASS  Full exact characteristic zero standard basis replay")
    certificate = build_certificate(args.equations)
    args.output.write_text(json.dumps(certificate, indent=2)+"\n")
    print("PASS  Exact order eight exclusion of every nonrigid centered real velocity")
    print("PASS  Two exact order eight algorithms and the order ten computation agree")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
