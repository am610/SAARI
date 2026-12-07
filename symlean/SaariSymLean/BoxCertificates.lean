module

public import CAS
public import CAS.Cert.Shard
public import FloatLib.Tactic.Interval
public meta import CAS.CEGA
public meta import CAS.Cert.Shard

/-!
# Certified Multi-Box & `GridBall` Mesh Certificates (`cega`, `interval`, `CAS.Cert`)

Models **SymLean** + **FloatLib** + **`CAS.Cert`** (<https://leandojo.org/leanpde.html>,
*arXiv:2612.04720*) as an in-kernel replacement for the external **`python-flint` (`arb`/`acb`)**
160-bit interval and multi-box verifiers in `verification/near_equal_unequal_index.py`,
`verification/balanced_tie_exclusion.py`, and `verification/single_repeated_tie_exclusion.py`:

1. **One-Line 3D Rational-Box Proof via `cega` (`near_equal_unequal_index.py` L167):**
   - Replaces 180 lines of manual `linarith` bounds with a single kernel-checked `cega` call
     proving `16.8 < C_min(λ, β, η)` (hence `16 < C`) across the entire 3D near-equal parameter
     hyperrectangle `λ ∈ [0.9968, 1.0032]`, `β ∈ [1.5840, 1.5909]`, `η ∈ [0.4984, 0.5016]`.
   - Also certifies `CAS.Certificate.EnclosedOn` on the 3D coordinate box in `ℝ^3` via `cega`.
2. **FloatLib `interval` & `cega` Enclosures for Irrational Powers & Balanced-Tie Windows:**
   - Encloses `(4 : ℝ) ^ (1 / 3 : ℝ)` via `interval`, and proves the balanced-tie 3D search-window
     ratio bounds (`main.tex` L15910–15941) via `cega`.
3. **`LeanPDE`-Style 96-Bit `CAS.Cert` Multi-Shard `GridBall` Verifier (`cert_shard` + `cert_aggregate`):**
   - Implements the exact `cert_shard` + `cert_aggregate` + `Cond.onIcc` + `GridBall` +
     `exists_cell` + `Cond.holds_of_run` kernel-certificate architecture used in `BlowupZoo` /
     `LeanPDE`: checks 16 dyadic mesh cells across `[257 / 256, 513 / 256]` across two shards
     (`saariGammaShard0`, `saariGammaShard1`, joined by `cert_aggregate saariGammaAll`) and lifts
     them to a universally quantified real lower bound on the balanced-tie cubic envelope!
-/

@[expose] public section

namespace SaariSymLean.BoxCertificates

open CAS.Certificate CAS.Cert CAS.Numerics CAS.Verified

/-! ## 1. 3D Near-Equal Mass Box Certificate via `cega` (`near_equal_unequal_index.py` L167) -/

/-- **One-Line 3D Near-Equal Center Lower Bound `16.8 < C` via `cega`
(`manuscript/main.tex` L15779–15797 & `near_equal_unequal_index.py` L167):**
Across the entire 3D parameter box `λ ∈ [0.9968, 1.0032]`, `β ∈ [1.5840, 1.5909]`,
`η ∈ [0.4984, 0.5016]`, the weighted-Jensen lower bound on the physical center parameter `C`
strictly exceeds `16.8` (and hence `16 < C`), proved in a single `cega` invocation! -/
theorem near_equal_3d_box_center_gt_16_8_cega
    (lam beta eta : ℝ)
    (hlam_lo : 9968 / 10000 ≤ lam) (hlam_hi : lam ≤ 10032 / 10000)
    (hbeta_lo : 15840 / 10000 ≤ beta) (hbeta_hi : beta ≤ 15909 / 10000)
    (heta_lo : 4984 / 10000 ≤ eta) (heta_hi : eta ≤ 5016 / 10000) :
    let M_A := 1 + lam ^ 2
    let M_B := beta ^ 3 * M_A / 4
    let m₂ := (1 - eta) * M_B
    let m₃ := eta * M_B
    let W := lam ^ 2 + M_B + lam ^ 2 * M_B + m₂ * m₃
    let U := lam ^ 2 + m₂ * m₃ / beta
    let I_min := W ^ 3 / ((M_A + M_B) * U ^ 2)
    let I_A := lam ^ 2 / M_A
    let I_B := eta * (1 - eta) * M_B * beta ^ 2
    let mu := M_A * M_B / (M_A + M_B)
    168 / 10 < (I_min - I_A - I_B) / mu := by
  dsimp only
  cega

set_option maxHeartbeats 600000 in
/-- **Certified `EnclosedOn` Range on a `ℝ^3` Coordinate Box (`CAS.Certificate.EnclosedOn`):**
Certifies two-sided bounds `[5.9, 6.1]` for the pair-mass weight sum `W(λ, β, η)` across the
3D near-equal box in `ℝ^3`. -/
theorem near_equal_weight_sum_enclosedOn_box :
    EnclosedOn
      (fun p : ℝ^3 ↦
        p 0 ^ 2 + p 1 ^ 3 * (1 + p 0 ^ 2) / 4 +
          p 0 ^ 2 * (p 1 ^ 3 * (1 + p 0 ^ 2) / 4) +
          (1 - p 2) * p 2 * (p 1 ^ 3 * (1 + p 0 ^ 2) / 4) ^ 2)
      {p : ℝ^3 |
        9968 / 10000 ≤ p 0 ∧ p 0 ≤ 10032 / 10000 ∧
        15840 / 10000 ≤ p 1 ∧ p 1 ≤ 15909 / 10000 ∧
        4984 / 10000 ≤ p 2 ∧ p 2 ≤ 5016 / 10000}
      (59 / 10 : ℝ) (61 / 10 : ℝ) := by
  cega

/-! ## 2. FloatLib `interval` & `cega` Bounds for `∛4` and Balanced-Tie Window -/

/-- **FloatLib `interval` Enclosure of `(4 : ℝ) ^ (1 / 3 : ℝ)`:**
Directly encloses the real cube root `4^(1/3)` in `(1.587401, 1.587402)` without manual IVT
constructions. -/
theorem rpow_cbrt_four_enclosure :
    1587401 / 1000000 < (4 : ℝ) ^ (1 / 3 : ℝ) ∧
      (4 : ℝ) ^ (1 / 3 : ℝ) < 1587402 / 1000000 := by
  constructor <;> interval

/-- **Balanced-Tie Outer Search-Window Ratio Enclosure via `cega`
(`manuscript/main.tex` L15910–15941 & `balanced_tie_exclusion.py`):**
For `c ∈ [1.587401, 1.587402]` (`c = ∛4`), `x ∈ [1.0013, 1.0032]`, and `y ∈ [1.0013, 1.0034]`
(`x y < 1.0063`), `c * x / y ∈ [1.584, 1.591]` in one `cega` step. -/
theorem balanced_tie_ratio_box_cega
    (c x y : ℝ)
    (hc_lo : 1587401 / 1000000 ≤ c) (hc_hi : c ≤ 1587402 / 1000000)
    (hx_lo : 10013 / 10000 ≤ x) (hx_hi : x ≤ 10032 / 10000)
    (hy_lo : 10013 / 10000 ≤ y) (hy_hi : y ≤ 10034 / 10000) :
    1584 / 1000 ≤ c * x / y ∧ c * x / y ≤ 1591 / 1000 := by
  cega

/-! ## 3. `LeanPDE`-Style 96-Bit `CAS.Cert` Multi-Shard `GridBall` Verifier (`cert_shard` + `cert_aggregate`) -/

/-- Exact dyadic mesh ball `(257 + 16 * k) / 256` (`(257 + 16 * k) / 2^8`) at 96-bit precision,
covering `[257 / 256, 513 / 256]` (`[1.00390625, 2.00390625]`) in 16 division-free dyadic cells. -/
def dyadicMeshBall (k : ℕ) : GridBall := gridBall 96 8 (Nat.add 257 (Nat.mul 16 k)) 0 0

/-- Real mesh point `(257 + 16 * k) / 256`. -/
noncomputable def dyadicMeshVal (k : ℕ) : ℝ := ((257 + 16 * k : ℕ) : ℝ) / 2 ^ 8

theorem dyadicMeshBall_encloses (k : ℕ) :
    (dyadicMeshBall k).EnclosesReal 96 (dyadicMeshVal k) :=
  enclosesReal_gridBall (by simp [dyadicMeshVal])

/-- Division-free `CAS.Cert.Cond` for cell `k` (`w ∈ [dyadicMeshVal k, dyadicMeshVal (k + 1)]`):
asserts `5 ≤ 34256 * (w - 1)³ + 10140 * (w - 1)² + 1437 * (w - 1)` (the cubic lower envelope of
the shifted balanced-tie resultant `R_Γ(1 + e) + 3` from `manuscript/main.tex` L15734–15759). -/
def saariGammaCellCond (k : ℕ) : Cond ℕ :=
  let inc : Expr (ℕ ⊕ ℕ) := .sub (Cond.cell 0) (.nat 1)
  .onIcc (Cond.dat k) (Cond.dat (Nat.add k 1)) 3
    (.le (.nat 5)
      (.add (.add (.mul (.nat 34256) (.pow inc 3)) (.mul (.nat 10140) (.pow inc 2)))
        (.mul (.nat 1437) inc)))

/-- Boolean cell checker at 96-bit `GridBall` precision. -/
def saariGammaCellTest (k : ℕ) : Bool :=
  (saariGammaCellCond k).run 96 dyadicMeshBall

/-- **Shard 0 (`cells 0..7`, `batch := 4`) evaluated in Lean's kernel:** -/
cert_shard saariGammaShard0 : saariGammaCellTest (below := 16) (start := 0) (count := 8)
  (batch := 4)
  (unfolding := [saariGammaCellTest, saariGammaCellCond, dyadicMeshBall, gridBall])

/-- **Shard 1 (`cells 8..15`, `batch := 4`) evaluated in Lean's kernel:** -/
cert_shard saariGammaShard1 : saariGammaCellTest (below := 16) (start := 8) (count := 8)
  (batch := 4)
  (unfolding := [saariGammaCellTest, saariGammaCellCond, dyadicMeshBall, gridBall])

/-- **Aggregated Certificate Joining Both Shards (`cert_aggregate`):** -/
cert_aggregate saariGammaAll : saariGammaCellTest (below := 16) (shards := saariGammaShard, 2)

/-- **Mesh-Covered Real Exclusion Bound via `cert_shard` + `cert_aggregate` + `exists_cell` +
`Cond.holds_of_run`:**
Lifts the sharded 96-bit `GridBall` checks to prove
`2 ≤ 34256 * (w - 1)³ + 10140 * (w - 1)² + 1437 * (w - 1) - 3` for every real
`w ∈ [257 / 256, 513 / 256]`. -/
theorem balanced_gamma_envelope_via_shards (w : ℝ)
    (hlo : 257 / 256 ≤ w) (hhi : w ≤ 513 / 256) :
    (2 : ℝ) ≤ 34256 * (w - 1) ^ 3 + 10140 * (w - 1) ^ 2 + 1437 * (w - 1) - 3 := by
  obtain ⟨k, hk, hk_lo, hk_hi⟩ :=
    exists_cell (t := dyadicMeshVal) (n := 16) (by norm_num)
      (by norm_num [dyadicMeshVal]; exact hlo) (by norm_num [dyadicMeshVal]; exact hhi)
  have hcell_ok : saariGammaCellTest k = true := saariGammaAll ⟨k, hk⟩
  have hholds :=
    Cond.holds_of_run dyadicMeshBall_encloses (saariGammaCellCond k) (fun _ ↦ 0) hcell_ok
  simp [saariGammaCellCond, Cond.holds, Cond.dat, Cond.cell] at hholds
  have hstep := hholds w hk_lo hk_hi
  linarith

end SaariSymLean.BoxCertificates
