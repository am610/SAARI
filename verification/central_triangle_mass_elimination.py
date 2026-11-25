"""Continue a completed modular mass basis with the ninth and tenth equations.

This is a finite field diagnostic. Every input is reconstructed and
fingerprinted. No affine modular conclusion is lifted to characteristic zero.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from time import perf_counter

from central_triangle_frame import export_frame
from rectangle_pilot import require


def export_continuation(base_path, equations_path):
    base = json.loads(base_path.read_text())
    require(base["status"] == "modular_diagnostic_completed" and base["characteristic"] > 3,
            "The continuation needs a completed modular frame basis")
    require(base["order"] == 8 and base["mass"] == "mu" and base["polynomial_mass"],
            "The base must be the entire polynomial mass family through order eight")
    require(not base.get("saturation_requested", False), "This continuation uses the original unsaturated basis")
    source = Path(base["source_equations"])
    require(hashlib.sha256(source.read_bytes()).hexdigest() == base["source_sha256"], "The base equations changed")
    original, _ = export_frame(source, prime=base["characteristic"], method="std", polynomial_mass=True)
    require(hashlib.sha256(original.encode()).hexdigest() == base["script_sha256"], "The base script changed")
    output = base["stdout"]
    require("FRAME_COMPLETED" in output and not re.search(r"^\s*\?", output, re.M), "The saved basis run is incomplete")
    basis = re.findall(r"^G\[(\d+)\]=(.*)$", output.split("MASS_ELIMINATION_RELATIONS", 1)[0], re.M)
    require([int(index) for index, _ in basis] == list(range(1, len(basis)+1)), "The basis transcript has missing entries")
    script, metadata = export_frame(equations_path, 10, prime=base["characteristic"], method="std", polynomial_mass=True)
    # Identical first six generators and ring declaration are essential for incremental std.
    old_prefix = original.split('print("FRAME_START")', 1)[0]
    prefix = script.split('print("FRAME_START")', 1)[0]
    old_generators = old_prefix.split("ideal I=", 1)[1].split(";", 1)[0].split(",\n")
    new_generators = prefix.split("ideal I=", 1)[1].split(";", 1)[0].split(",\n")
    require(old_generators == new_generators[:6], "Order ten input does not extend the saved order eight input")
    require(old_prefix.split("ideal I=", 1)[0] == prefix.split("ideal I=", 1)[0], "The monomial order changed")
    script = prefix+"ideal B="+",\n".join(value for _, value in basis)+";\n"
    script += ('attrib(B,"isSB",1);\nprint("CONTINUATION_START");\n'
               'poly f9=reduce(I[7],B);\npoly f10=reduce(I[8],B);\n'
               'print("NINTH_REMAINDER");f9;\nprint("TENTH_REMAINDER");f10;\n'
               'print("MASS_GCD");poly D=gcd(B[1],f10);D;\n'
               'print("MASS_FACTORIZATION");factorize(D);\n'
               'ideal G=std(B,ideal(f9,f10));\nprint("CONTINUED_BASIS");G;\n'
               'print("CONTINUATION_COMPLETED");\nquit;\n')
    return script, {"schema": 1, "characteristic": base["characteristic"],
                    "scope": "Modular diagnostic of the symbolic central mass family through order ten",
                    "base_certificate": str(base_path), "base_sha256": hashlib.sha256(base_path.read_bytes()).hexdigest(),
                    "order_ten_equations": str(equations_path), "order_ten_sha256": metadata["source_sha256"],
                    "modular_output_is_characteristic_zero_proof": False,
                    "all_positive_masses_proved": False, "real_velocity_candidate_established": False,
                    "incremental_basis_input_verified": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path("central_triangle_frame_mass_modular.json"))
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_symbolic_order_ten.json"))
    parser.add_argument("--script", type=Path, default=Path("audit/central_triangle_mass_elimination.sing"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_mass_elimination.json"))
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--timeout", type=float, default=600)
    args = parser.parse_args()
    script, data = export_continuation(args.base, args.equations)
    args.script.parent.mkdir(parents=True, exist_ok=True)
    args.script.write_text(script)
    data.update(script=str(args.script), script_sha256=hashlib.sha256(script.encode()).hexdigest(), status="exported")
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    if args.run:
        executable = shutil.which("Singular")
        require(executable is not None, "Install Singular for the mass continuation")
        log = args.script.with_suffix(".log")
        started = perf_counter()
        data.update(status="running", output_log=str(log))
        args.output.write_text(json.dumps(data, indent=2)+"\n")
        try:
            with log.open("w") as stream:
                result = subprocess.run([executable, "-q", str(args.script)], stdout=stream, stderr=subprocess.STDOUT, timeout=args.timeout)
            output = log.read_text()
            failed = result.returncode != 0 or re.search(r"^\s*\?", output, re.M) is not None
            complete = "CONTINUATION_COMPLETED" in output
            data.update(status="cas_error" if failed else "incomplete_calculation" if not complete else "modular_diagnostic_completed",
                        stdout=output, exit_code=result.returncode)
        except subprocess.TimeoutExpired:
            data.update(status="timeout", partial_stdout=log.read_text(), timeout_seconds=args.timeout)
        data["elapsed_seconds"] = round(perf_counter()-started, 3)
        args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(f"Saved {args.script}; status {data['status']}")


if __name__ == "__main__":
    main()
