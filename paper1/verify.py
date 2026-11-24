"""Replay the checks supporting Paper 1 using its frozen source snapshot."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic


ROOT = Path(__file__).resolve().parents[1]
BASE = "b6049d1cf4a1cb13144c015cc08e3b6c92dd5b3b"
OUTPUT = "paper1-generated"


def checks(singular, recompute_cas):
    commands = [("unit-tests", ("-m", "unittest", "discover", "-v"))]
    commands.extend((name, (f"{name}.py",)) for name in (
        "square_pilot", "square_neighborhood", "central_neighborhoods",
        "affine_dependence", "affine_line_potential", "parallelogram_infinity",
        "fixed_disjoint_pairs", "fixed_adjacent_pairs", "fixed_center_radii",
        "fixed_incident_center", "fixed_disjoint_center", "cluster_harmonics",
        "finite_complex_limits", "true_triple_puiseux", "degree_eight_coincidence",
        "distance_curve_degree", "normalized_flow", "rectangle_pilot",
    ))
    commands.append(("rectangle-family", ("rectangle_family.py", "--half-sides", "5", "12")))
    commands.extend((name, (f"{name}.py", "--output", f"{OUTPUT}/{name}.json")) for name in (
        "rectangle_symbolic", "rectangle_exceptions", "rectangle_global",
        "rhombus_global", "spin_projection", "gram_flow", "central_equal_mass",
        "central_triangle_frame_audit", "central_triangle_global", "configuration_generic",
    ))
    commands.extend([
        ("configuration-projective", ("configuration_generic.py", "--energy-projective",
                                      "--output", f"{OUTPUT}/configuration-projective.json")),
        ("central-triangle-equations", ("central_triangle_search.py", "--script",
                                        f"{OUTPUT}/triangle.sing", "--output",
                                        f"{OUTPUT}/triangle.json")),
        ("central-triangle-projection", ("central_triangle_frame_projection.py", "--singular", singular)),
    ])
    if recompute_cas:
        commands.append(("central-triangle-exact-basis", ("central_triangle_global.py", "--recompute",
                                                          "--output", f"{OUTPUT}/triangle-recomputed.json")))
    return commands


def unpack_snapshot(destination):
    archive = subprocess.run(["git", "archive", BASE], cwd=ROOT, check=True, capture_output=True).stdout
    subprocess.run(["tar", "-xf", "-"], cwd=destination, input=archive, check=True)
    (destination / OUTPUT).mkdir()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--singular", default="Singular")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--recompute-cas", action="store_true")
    args = parser.parse_args()
    singular = shutil.which(args.singular)
    if singular is None:
        parser.error("Singular is required for the central-triangle projection")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)

    with TemporaryDirectory(prefix="saari-paper1-audit-") as temp:
        destination = Path(temp)
        unpack_snapshot(destination)

        def run(check):
            name, arguments = check
            started = monotonic()
            with (logs / f"{name}.log").open("w") as log:
                process = subprocess.run([sys.executable, *arguments], cwd=destination,
                                         stdout=log, stderr=subprocess.STDOUT)
            elapsed = round(monotonic() - started, 2)
            status = "PASS" if process.returncode == 0 else "FAIL"
            print(f"{status} {name} ({elapsed:g}s)", flush=True)
            return {"check": name, "arguments": arguments, "exit_code": process.returncode,
                    "seconds": elapsed}

        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            results = list(executor.map(run, checks(singular, args.recompute_cas)))

    report = {"source": BASE, "python": sys.version, "recompute_cas": args.recompute_cas,
              "checks": results}
    (logs / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return int(any(result["exit_code"] != 0 for result in results))


if __name__ == "__main__":
    raise SystemExit(main())
