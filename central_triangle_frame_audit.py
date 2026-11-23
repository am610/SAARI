"""Verify an explicit central triangle polynomial identity without Singular.

The witness is for central mass one. Rational polynomial multiplication
uses FLINT, followed by the exact coefficient relation h**2=3. A nonzero
constant target excludes every complex zero of the frame equations.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
from time import perf_counter

import sympy as sp

from central_triangle_frame import export_frame
from rectangle_pilot import require


def pack_witness(log_path, source_script, archive_path, generation):
    output = log_path.read_text()
    require("WITNESS_COMPLETED" in output and not re.search(r"^\s*\?", output, re.M),
            "Only a completed error free lift transcript can be packed")
    require(re.search(r"IDENTITY_CHECK\s+0\s+MULTIPLIER_1", output) is not None,
            "The lift transcript must report its exact zero residual")
    multipliers = []
    for index in range(1, 7):
        require(output.count(f"MULTIPLIER_{index}\n") == 1, "A multiplier is missing or duplicated")
        multiplier = output.split(f"MULTIPLIER_{index}\n", 1)[1].split("MULTIPLIER_", 1)[0].split("WITNESS_COMPLETED", 1)[0].strip()
        multipliers.append(multiplier)
    data = {"schema": 1, "coefficient_field": "Q(sqrt(3))", "radical_variable": "h",
            "radical_equation": "h**2-3", "variables": ["Y", "X", "b", "c", "w", "h"],
            "identity_target": "1", "source_script": str(source_script),
            "source_script_sha256": hashlib.sha256(source_script.read_bytes()).hexdigest(),
            "generation_script": str(generation),
            "generation_script_sha256": hashlib.sha256(generation.read_bytes()).hexdigest(),
            "central_mass": "1", "inertia_derivative_orders": [2, 4, 5, 6, 7, 8],
            "multipliers": multipliers}
    archive_path.write_bytes(gzip.compress((json.dumps(data, indent=2)+"\n").encode(), compresslevel=9, mtime=0))


def verify_identity(archive_path, equations_path):
    try:
        from flint import fmpq_mpoly_ctx, fmpq_mpoly
    except ImportError as exc:
        raise RuntimeError("Install requirements-audit.txt to verify the arithmetic witness") from exc
    # Exact proof coefficients legitimately exceed Python's decimal input limit.
    sys.set_int_max_str_digits(0)
    started = perf_counter()
    data = json.loads(gzip.decompress(archive_path.read_bytes()))
    require(data["schema"] == 1 and data["central_mass"] == "1", "This witness covers central mass one")
    require(data["variables"] == ["Y", "X", "b", "c", "w", "h"], "Unexpected witness variables")
    require(data["inertia_derivative_orders"] == [2, 4, 5, 6, 7, 8], "Unexpected inertia conditions")
    script, metadata = export_frame(equations_path, mass=sp.S.One)
    script_hash = hashlib.sha256(script.encode()).hexdigest()
    require(script_hash == data["source_script_sha256"], "The witness mathematical input has changed")
    require(Path(data["source_script"]).read_text() == script, "The saved exact script differs from its reconstruction")
    require(hashlib.sha256(Path(data["generation_script"]).read_bytes()).hexdigest() == data["generation_script_sha256"],
            "The witness generation script has changed")
    generators = script.split("ideal I=", 1)[1].split(";", 1)[0].split(",\n")
    require(len(data["multipliers"]) == len(generators) == 6, "The transformation needs all six generators")
    context = fmpq_mpoly_ctx.get(tuple(data["variables"]))

    def reduce_radical(polynomial):
        coefficients = {}
        for powers, coefficient in polynomial.to_dict().items():
            exponent = powers[-1]
            key = powers[:-1]+(exponent % 2,)
            coefficients[key] = coefficients.get(key, 0)+coefficient*3**(exponent//2)
        return context.from_dict(coefficients)

    target = reduce_radical(fmpq_mpoly(data["identity_target"], context))
    require(bool(target), "The identity target must be a nonzero field element")
    require(all(not any(powers[:-1]) for powers in target.to_dict()), "The identity target must be constant in the physical variables")
    # A+B*h is nonzero in Q(sqrt(3)) unless both rational coefficients vanish.
    # The target above is in this unique reduced form, so no sign assumption is needed.
    total = context.constant(0)
    counts = []
    for multiplier, generator in zip(data["multipliers"], generators):
        polynomial = fmpq_mpoly(multiplier, context)
        counts.append(len(polynomial.to_dict()))
        total = reduce_radical(total+polynomial*fmpq_mpoly(generator, context))
    require(total == target, "The exact multiplier identity does not hold")
    return {"schema": 1, "scope": "All centered real velocities at the equilateral triangle with central mass one",
            "identity_verified": True, "arithmetic_backend": "python-flint rational multivariate polynomials",
            "coefficient_relation": "h**2=3", "identity_target_nonzero": True,
            "source_equations": str(equations_path), "source_sha256": metadata["source_sha256"],
            "source_script_sha256": script_hash, "witness_archive": str(archive_path),
            "witness_sha256": hashlib.sha256(archive_path.read_bytes()).hexdigest(),
            "multiplier_term_counts": counts, "checked_through_derivative": 8,
            "nonzero_mean_branch_excluded_by_identity": True,
            "zero_mean_branch": "The fourth identity is alpha*(a**2+t**2)=0 with alpha=9+3*sqrt(3)>0",
            "all_centered_velocities_at_mass_one_proved": True,
            "all_positive_masses_proved": False, "lean_formalization_completed": False,
            "verification_seconds": round(perf_counter()-started, 3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=Path("audit/central_triangle_frame_mu_one_identity.json.gz"))
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_symbolic_equations.json"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_frame_audit_certificate.json"))
    parser.add_argument("--pack-log", type=Path, help="Pack a completed lift log before independently verifying its identity")
    parser.add_argument("--generation-script", type=Path, default=Path("audit/central_triangle_frame_mu_one_lift.sing"))
    args = parser.parse_args()
    if args.pack_log:
        pack_witness(args.pack_log, Path("audit/central_triangle_frame_mu_one_exact.sing"), args.witness, args.generation_script)
    result = verify_identity(args.witness, args.equations)
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(f"Verified the exact multiplier identity; saved {args.output}")


if __name__ == "__main__":
    main()
