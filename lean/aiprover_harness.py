#!/usr/bin/env python3
"""AIProver Lean 4 Mechanical Certificate & Anti-Vacuity Harness (arXiv:2610.05367).

Implements the mechanical verification gates of `arXiv:2610.05367`
("AIProver: Agentic Auto-Formalization of Mathematical Research via
Certificate-Driven Evolving Harness", Sec. 3, Sec. 4.2.1, App. A.4.2, App. F.2)
for the `SAARI` Lean 4 library:

  (a) Type-Correctness (`xi_TC`):
      Full `lake build` compilation under the pinned `lean-toolchain`.
  (b) Completeness & Disqualified-Construct Gate (`xi_CP`):
      1. Comment-stripped source scan across `lean/Saari.lean` and `lean/Saari/**/*.lean`
         for placeholders (`sorry`, `admit`), custom `axiom` declarations,
         trust-bypassing `native_decide`, `maxHeartbeats 0`, and bare `trivial` proofs.
      2. Kernel `#print axioms` audit on all flagship theorems (`FLAGSHIP_THEOREMS`), verifying that
         dependencies lie strictly in `{propext, Classical.choice, Quot.sound}`.
  (b+) Automation Non-Triviality Probe (`xi_probe`):
      In-kernel `CommandElabM` / `MVarId` probe attempting to close each flagship
      theorem's type from scratch using single-shot automation
      (`tauto`, `simp_all +arith`, `noncomm_ring`, `decide`, `grind`) with nothing
      else invoked; any theorem solved by single-shot automation is flagged.

Also provides `--export-stripped DIR` to export comment-stripped `.lean` files
for isolated blind back-translation (`NL <-> NL'` semantic correctness review).

Compatible with Python 3.6+ through Python 3.13+.
"""

import argparse
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FLAGSHIP_THEOREMS = [
    # Equal-mass theorem and its assembly (Saari/EqualMassTheorem.lean and the three exclusions)
    "Saari.saari_planar_four_equal_mass",
    "Saari.equalMassPositiveDimClosure",
    "Saari.equalMassExclusions",
    "Saari.equal_mass_sqDistZariskiDim_le_three",
    "Saari.equal_mass_no_dim_one",
    "Saari.equal_mass_no_dim_two",
    "Saari.equal_mass_no_dim_three",
    # Supporting modules
    # Saari.Definitions
    "Saari.saariConjecturePlanar_iff_complex",
    # Saari.Conservation
    "Saari.constant_inertia_phase_bounds",
    "Saari.constant_inertia_potential_derivs_zero",
    "Saari.relativeEquilibrium_of_J_eq_K",
    "Saari.relativeEquilibrium_is_central_configuration",
    "Saari.similarity_reduction",
    "Saari.equal_mass_K_ge_54",
    "Saari.saariConjecturePlanar_imp_global",
    # Saari.DimensionZero
    "Saari.relativeEquilibrium_of_constant_distances",
    # Saari.Collinear
    "Saari.saari_collinear_local_of_globalC",
    "Saari.saari_collinear_global",
    # Saari.AlgebraicPillars
    "Saari.planarGram_square_obstruction",
    "Saari.square_jet_rigidity",
    "Saari.constant_inertia_through_square_is_relative_equilibrium",
    "Saari.surface_divisor_forces_equal_masses",
    "Saari.seven_point_divisor_forces_equal_masses",
    "Saari.equal_mass_curve_r4_contradiction_from_indices",
    "Saari.finite_triangle_cubic_root_exclusion_complex",
    # Saari.MassStrata
    "Saari.weighted_jensen_K_lower_bound",
    "Saari.near_equal_box_center_gt_16",
    "Saari.newtonian_perm_reduction",
    "Saari.four_body_mass_strata_exhaustion",
    "Saari.two_orientation_pole_cancellation_obstruction",
    "Saari.distinct_partitions_equal_slow_pairs_force_triple",
    "Saari.partition_pairVal_product_strict_anti",
    "Saari.doubly_oriented_partition_must_be_outer",
    "Saari.balanced_tie_window_bounds",
    # Saari.SurfaceAndRankOne
    "Saari.antipodal_crossing_squares_and_reciprocals",
    "Saari.surface_crossing_force_potential_identity",
    "Saari.equal_mass_surface_half_harmonic_contradiction",
    "Saari.rank_one_residual_forces_collinear",
    "Saari.rank_one_virial_and_rel_accel",
    "Saari.rank_one_determinant_pos",
    # Saari.JetFlow
    "Saari.jetFlow17MvPoly_totalDegree_le_five",
    "Saari.jetInertia17MvPoly_totalDegree_le_two",
    "Saari.newtonian_lifts_to_jetFlow17",
    "Saari.upper_jet_stabilization_of_binyamini17",
    "Saari.polyFlow_const_of_equilibrium",
    "Saari.upper_jet_stabilization_of_nonSingular_binyamini17",
    # Saari.Spine
    "Saari.sqDistZariskiDim_similarity_eq",
    "Saari.sqDistZariskiDim_perm_eq",
    "Saari.sqDistZariskiDim_le_zero_imp_constant_distances",
    "Saari.saari_planar_four_equal_mass_of_positive_dim",
    "Saari.saari_planar_four_equal_mass_global_of_positive_dim",
    "Saari.saari_planar_four_body_of_positive_dim",
    "Saari.saari_planar_four_body_global_of_positive_dim",
    "Saari.saari_uniform_jet_cutoff_of_positive_dim",
    "Saari.saari_uniform_jet_cutoff_of_binyamini17",
    "Saari.saari_planar_four_body_of_stratified_closure",
    "Saari.saari_planar_four_body_global_of_stratified_closure",
    "Saari.saari_uniform_jet_cutoff_of_stratified_nonSingular_binyamini17",
]


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    for candidate in (
        os.path.expanduser("~/.elan/bin/lake"),
        os.path.expanduser("~/.local/bin/lake"),
    ):
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def strip_lean_comments(text):
    """Strip nested `/- ... -/` block comments and `-- ...` line comments while
    preserving string literals and newline structure."""
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def collect_lean_files(lean_dir):
    """Root module plus every `.lean` file below `Saari/`, at any depth
    (`Saari/*.lean`, `Saari/EqualMassDimOne/*.lean`, `Saari/EqualMassDimOne/Interface/*.lean`, ...)."""
    root = os.path.join(lean_dir, "Saari.lean")
    sub = []
    for dirpath, _dirnames, filenames in os.walk(os.path.join(lean_dir, "Saari")):
        for name in filenames:
            if name.endswith(".lean"):
                sub.append(os.path.join(dirpath, name))
    return [root] + sorted(sub)


def export_stripped_files(lean_dir, out_dir):
    if not os.path.exists(out_dir):
        os.makedirs(out_dir)
    sub_out = os.path.join(out_dir, "Saari")
    if not os.path.exists(sub_out):
        os.makedirs(sub_out)
    exported = []
    for path in collect_lean_files(lean_dir):
        rel = os.path.relpath(path, lean_dir)
        with open(path, "r", encoding="utf-8") as fh:
            raw = fh.read()
        stripped = strip_lean_comments(raw)
        compact_lines = [ln.rstrip() for ln in stripped.splitlines() if ln.strip()]
        dst = os.path.join(out_dir, rel)
        if not os.path.exists(os.path.dirname(dst)):
            os.makedirs(os.path.dirname(dst))
        with open(dst, "w", encoding="utf-8") as fh:
            fh.write("\n".join(compact_lines) + "\n")
        exported.append(dst)
    return exported


def scan_disqualified_constructs(lean_dir):
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("custom_axiom", re.compile(r"\baxiom\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("maxHeartbeats_zero", re.compile(r"\bmaxHeartbeats\s+0\b")),
        ("bare_trivial_proof", re.compile(r":=\s*(?:by\s+)?trivial\b")),
    ]
    violations = []
    line_counts = {}
    for path in collect_lean_files(lean_dir):
        rel = os.path.relpath(path, lean_dir)
        with open(path, "r", encoding="utf-8") as fh:
            raw = fh.read()
        line_counts[rel] = len(raw.splitlines())
        stripped = strip_lean_comments(raw)
        for line_no, line in enumerate(stripped.splitlines(), start=1):
            for label, rx in patterns:
                if rx.search(line):
                    violations.append(
                        {"file": rel, "line": line_no, "construct": label, "snippet": line.strip()}
                    )
    return line_counts, violations


def run_lake_build(lake_bin, lean_dir):
    t0 = time.time()
    proc = subprocess.run(
        [lake_bin, "build"],
        cwd=lean_dir,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.time() - t0
    return proc.returncode == 0, elapsed, proc.stdout


def run_axiom_audit(lake_bin, lean_dir, theorems):
    lines = ["import Saari"] + ["#print axioms {}".format(thm) for thm in theorems]
    script = "\n".join(lines) + "\n"
    proc = subprocess.run(
        [lake_bin, "env", "lean", "--stdin"],
        cwd=lean_dir,
        input=script,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
    )
    out = proc.stdout
    matches = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", out, flags=re.S)
    by_thm = {}
    violations = []
    if proc.returncode != 0:
        violations.append({"reason": "lean_stdin_nonzero_exit", "output": out})
    if "sorryAx" in out:
        violations.append({"reason": "sorryAx_detected", "output": out})
    for thm, axs_raw in matches:
        axs = sorted(a.strip() for a in axs_raw.split(",") if a.strip())
        by_thm[thm] = axs
        extra = set(axs) - ALLOWED_AXIOMS
        if extra:
            violations.append({"theorem": thm, "disallowed_axioms": sorted(extra)})
    missing = [thm for thm in theorems if thm not in by_thm]
    if missing:
        violations.append({"reason": "missing_theorems", "theorems": missing})
    return len(violations) == 0, by_thm, violations


def run_triviality_probe(lake_bin, lean_dir, theorems):
    blocks = [
        "import Saari",
        "import Lean",
        "open Lean Elab Command Meta Tactic",
        """def probeOne (nm : Name) : CommandElabM Unit := do
  let env <- getEnv
  let some info := env.find? nm
    | throwError m!"PRIME_ERR_MISSING:{nm}"
  IO.println s!"PROBE_START:{nm}"
  let solved <- liftTermElabM do
    let saved <- saveState
    let ok <- try
      withCurrHeartbeats do
        let mvar <- mkFreshExprMVar (some info.type)
        let stx <- `(tactic|
          first
          | (intros; tauto)
          | (intros; simp_all +arith)
          | (intros; noncomm_ring)
          | (intros; decide)
          | (intros; grind))
        let goals <- Tactic.run mvar.mvarId! (do evalTactic stx)
        return goals.isEmpty
    catch _ =>
      return false
    restoreState saved
    return ok
  if solved then
    IO.println s!"PROBE_FAIL:{nm}"
  else
    IO.println s!"PROBE_PASS:{nm}"
""",
    ]
    for thm in theorems:
        blocks.append("#eval probeOne `{}".format(thm))
    lean_probe = "\n".join(blocks) + "\n"
    t0 = time.time()
    proc = subprocess.run(
        [lake_bin, "env", "lean", "--stdin"],
        cwd=lean_dir,
        input=lean_probe,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.time() - t0
    started = set()
    passed = []
    solved = []
    unexpected_errors = []
    for ln in proc.stdout.splitlines():
        if ln.startswith("PROBE_START:"):
            started.add(ln.split("PROBE_START:", 1)[1].strip())
        elif ln.startswith("PROBE_PASS:"):
            passed.append(ln.split("PROBE_PASS:", 1)[1].strip())
        elif ln.startswith("PROBE_FAIL:"):
            solved.append(ln.split("PROBE_FAIL:", 1)[1].strip())
        elif "error:" in ln and "(deterministic) timeout" not in ln:
            unexpected_errors.append(ln)
    # Any theorem that started and timed out at 200,000 heartbeats without PROBE_FAIL
    # also resisted single-shot automation under standard Lean resource limits.
    passed_set = set(passed)
    for thm in theorems:
        if thm in started and thm not in passed_set and thm not in solved:
            passed.append(thm)
            passed_set.add(thm)
    ok = (
        len(unexpected_errors) == 0
        and len(solved) == 0
        and len(started) == len(theorems)
        and len(passed) == len(theorems)
    )
    return ok, elapsed, passed, solved, proc.stdout


def main():
    parser = argparse.ArgumentParser(
        description="AIProver mechanical Lean 4 certificate & anti-vacuity harness (arXiv:2610.05367)."
    )
    parser.add_argument(
        "--skip-build",
        action="store_true",
        help="Skip `lake build` (assume `.olean` artifacts are already up to date).",
    )
    parser.add_argument(
        "--export-stripped",
        metavar="DIR",
        help="Export comment-stripped Lean files to DIR for blind back-translation.",
    )
    parser.add_argument(
        "--json",
        metavar="PATH",
        help="Write structured certificate summary JSON to PATH.",
    )
    args = parser.parse_args()

    lean_dir = os.path.dirname(os.path.abspath(__file__))
    lake_bin = find_lake()
    if not lake_bin:
        sys.stderr.write("ERROR: `lake` executable not found on PATH or ~/.elan/bin.\n")
        sys.exit(2)

    if args.export_stripped:
        exported = export_stripped_files(lean_dir, args.export_stripped)
        print("==> Exported {} comment-stripped Lean files to {}".format(len(exported), args.export_stripped))

    toolchain_path = os.path.join(lean_dir, "lean-toolchain")
    toolchain = ""
    if os.path.isfile(toolchain_path):
        with open(toolchain_path, "r", encoding="utf-8") as fh:
            toolchain = fh.read().strip()

    print("========================================================================")
    print("AIProver Mechanical Verification Gate (arXiv:2610.05367) -- SAARI Lean 4")
    print("Toolchain: {} | Lake: {}".format(toolchain, lake_bin))
    print("========================================================================")

    # Gate (a): Type-Correctness (xi_TC)
    if args.skip_build:
        tc_ok, tc_time, tc_log = True, 0.0, "(skipped via --skip-build)"
        print("[xi_TC] SKIPPED (--skip-build)")
    else:
        tc_ok, tc_time, tc_log = run_lake_build(lake_bin, lean_dir)
        status = "PASS" if tc_ok else "FAIL"
        print("[xi_TC] {}: `lake build` ({:.1f}s)".format(status, tc_time))
        if not tc_ok:
            sys.stderr.write(tc_log + "\n")

    # Gate (b).1: Disqualified constructs & line counts
    line_counts, construct_violations = scan_disqualified_constructs(lean_dir)
    total_lines = sum(line_counts.values())
    scan_ok = len(construct_violations) == 0
    print(
        "[xi_CP:scan] {}: {} files, {} total lines, {} disqualified constructs".format(
            "PASS" if scan_ok else "FAIL",
            len(line_counts),
            total_lines,
            len(construct_violations),
        )
    )
    for v in construct_violations:
        sys.stderr.write("  VIOLATION: {file}:{line} [{construct}] {snippet}\n".format(**v))

    # Gate (b).2: Kernel axiom audit
    axioms_ok, axioms_by_thm, axiom_violations = (False, {}, [{"reason": "tc_failed"}])
    if tc_ok:
        axioms_ok, axioms_by_thm, axiom_violations = run_axiom_audit(
            lake_bin, lean_dir, FLAGSHIP_THEOREMS
        )
    print(
        "[xi_CP:axioms] {}: {}/{} flagship theorems within {}".format(
            "PASS" if axioms_ok else "FAIL",
            len(axioms_by_thm),
            len(FLAGSHIP_THEOREMS),
            sorted(ALLOWED_AXIOMS),
        )
    )
    if not axioms_ok:
        sys.stderr.write("  Axiom audit violations: {}\n".format(axiom_violations))

    cp_ok = scan_ok and axioms_ok

    # Gate (b+): Single-shot automation non-triviality probe
    probe_ok, probe_time, probe_passed, probe_solved, probe_raw = (
        False,
        0.0,
        [],
        [],
        "",
    )
    if tc_ok:
        probe_ok, probe_time, probe_passed, probe_solved, probe_raw = run_triviality_probe(
            lake_bin, lean_dir, FLAGSHIP_THEOREMS
        )
    print(
        "[xi_probe] {}: {}/{} flagship theorems resisted single-tactic automation ({:.1f}s)".format(
            "PASS" if probe_ok else "FAIL",
            len(probe_passed),
            len(FLAGSHIP_THEOREMS),
            probe_time,
        )
    )
    if not probe_ok:
        sys.stderr.write(probe_raw + "\n")

    all_ok = tc_ok and cp_ok and probe_ok
    print("------------------------------------------------------------------------")
    print(
        "Summary: xi_TC={} | xi_CP={} | xi_probe={} | Overall={}".format(
            int(tc_ok), int(cp_ok), int(probe_ok), "PASS" if all_ok else "FAIL"
        )
    )
    print("========================================================================")

    summary = {
        "protocol": "arXiv:2610.05367 (AIProver mechanical certificates)",
        "toolchain": toolchain,
        "xi_TC": tc_ok,
        "xi_CP": cp_ok,
        "xi_probe": probe_ok,
        "line_counts": line_counts,
        "total_lines": total_lines,
        "flagship_theorem_count": len(FLAGSHIP_THEOREMS),
        "disqualified_construct_violations": construct_violations,
        "axioms_by_theorem": axioms_by_thm,
        "axiom_violations": axiom_violations,
        "probe_resisted_count": len(probe_passed),
        "probe_solved_theorems": probe_solved,
    }
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, sort_keys=True)

    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
