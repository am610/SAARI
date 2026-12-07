#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
if ! "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang" --version >/dev/null 2>&1; then
  export LEAN_CC="${LEAN_CC:-$ROOT_DIR/scripts/lean-cc.sh}"
  export LEAN_AR="${LEAN_AR:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/llvm-ar}"
fi

cd "$ROOT_DIR"

echo "==> [1/3] Building SaariSymLean with Lean v4.36.0 + SymLean (kernel certificate profile) ..."
lake build

echo "==> [2/3] Scanning SaariSymLean sources for sorry / admit / custom axiom / native_decide ..."
python3 - <<'PY'
import glob, pathlib, re, sys

files = ["SaariSymLean.lean"] + sorted(glob.glob("SaariSymLean/*.lean"))
def strip_comments(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)

bad = []
for f in files:
    txt = strip_comments(pathlib.Path(f).read_text(encoding="utf-8"))
    for tok in ("sorry", "admit", "axiom", "native_decide"):
        if re.search(rf"\b{tok}\b", txt):
            bad.append((f, tok))

if bad:
    sys.exit(f"FAIL: forbidden constructs detected: {bad}")
print(f"OK: 0 sorry, 0 admit, 0 custom axiom, 0 native_decide across {len(files)} files.")
PY

echo "==> [3/3] Auditing kernel axioms on all 29 SaariSymLean theorems ..."
OUT="$(lake env lean --stdin <<'LEAN'
import SaariSymLean
#print axioms SaariSymLean.SymbolicPillars.finite_triangle_heron_clearing_cas
#print axioms SaariSymLean.SymbolicPillars.finite_triangle_distinct_cube_clearing_cas
#print axioms SaariSymLean.SymbolicPillars.golden_profile_ideal_membership_cas
#print axioms SaariSymLean.SymbolicPillars.golden_profile_groebner_span_eq
#print axioms SaariSymLean.SymbolicPillars.golden_profile_is_lex_groebner
#print axioms SaariSymLean.SymbolicPillars.cubic_root_isotropy_ideal_membership_cas
#print axioms SaariSymLean.SymbolicPillars.equilateral_tetrahedron_gram_unit_ideal_obstruction_cas
#print axioms SaariSymLean.SymbolicPillars.one_equal_cycle_linear_clearing_cas
#print axioms SaariSymLean.SymbolicPillars.one_equal_cycle_factors_coprime_cas
#print axioms SaariSymLean.SymbolicPillars.half_harmonic_potential_radial_op_cas
#print axioms SaariSymLean.SymbolicPillars.half_harmonic_force_radial_op_cas
#print axioms SaariSymLean.RootIsolation.balanced_gamma_resultant_mem_ideal_cas
#print axioms SaariSymLean.RootIsolation.balanced_gamma_taylor_shift_cas
#print axioms SaariSymLean.RootIsolation.balanced_gamma_unique_real_root
#print axioms SaariSymLean.RootIsolation.balanced_gamma_root_isolated_1e7
#print axioms SaariSymLean.RootIsolation.balanced_gamma_strict_pos_above_10021
#print axioms SaariSymLean.RootIsolation.cbrt_two_unique_and_isolated
#print axioms SaariSymLean.RootIsolation.cbrt_four_unique_and_isolated
#print axioms SaariSymLean.RootIsolation.independent_profile_deg12_no_real_roots
#print axioms SaariSymLean.RootIsolation.independent_profile_deg12_strictly_pos
#print axioms SaariSymLean.RootIsolation.one_equal_cycle_deg30_even_reduction_cas
#print axioms SaariSymLean.RootIsolation.one_equal_cycle_deg30_left_root
#print axioms SaariSymLean.RootIsolation.one_equal_cycle_deg30_right_root
#print axioms SaariSymLean.RootIsolation.one_equal_cycle_deg30_neg_interior
#print axioms SaariSymLean.BoxCertificates.near_equal_3d_box_center_gt_16_8_cega
#print axioms SaariSymLean.BoxCertificates.near_equal_weight_sum_enclosedOn_box
#print axioms SaariSymLean.BoxCertificates.rpow_cbrt_four_enclosure
#print axioms SaariSymLean.BoxCertificates.balanced_tie_ratio_box_cega
#print axioms SaariSymLean.BoxCertificates.balanced_gamma_envelope_via_shards
LEAN
)"
echo "$OUT"

AXIOM_OUT="$OUT" python3 - <<'PY'
import os, re, sys

out = os.environ["AXIOM_OUT"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", out, flags=re.S)
if len(matches) != 29:
    sys.exit(f"FAIL: expected 29 theorem axiom reports, got {len(matches)}")
for thm, raw in matches:
    axs = {a.strip() for a in raw.split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        sys.exit(f"FAIL: {thm} uses non-standard axioms {sorted(extra)}")
print(f"OK: All {len(matches)}/29 SaariSymLean theorems depend strictly on {sorted(allowed)}!")
PY
