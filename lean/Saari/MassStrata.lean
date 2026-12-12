import Saari.DimensionZero
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mass-Stratum Classification, Weighted Jensen Bound, and Unequal-Index Tie Reductions (`0 sorry`)

This file formalizes in Lean 4 (`0 sorry`, `0 axiom`) the analytical, algebraic, and combinatorial
foundations of the unequal-mass `d = 1` proof spine from `manuscript/main.tex` that previously lay
outside Lean:

1. **General `n`-Body Weighted Jensen Inequality (`weighted_jensen_K_lower_bound`):**
   For *any* `n ≥ 2`, any `G > 0`, any positive masses `m : Fin n → ℝ`, and any collision-free
   configuration `z : Fin n → ℂ` (`manuscript/main.tex` Section `sec:finite-exception-saari`):
   `G² (∑_{i < j} mᵢ mⱼ)³ ≤ (∑ᵢ mᵢ) I(z) U(z)²`.
   Specializing to `n = 4, G = 1, m = (1, 1, 1, 1)` immediately yields `54 ≤ I(z) U(z)²`.
2. **Certified Physical Real-Center Lower Bound `16 < C` on the Full 256-Box Domain
   (`near_equal_box_center_gt_16`, `manuscript/main.tex` Section `sec:finite-exception-saari`):**
   Proves directly over the entire 256-box parameter hyperrectangle
   `|λ - 1| ≤ 0.0032, |β - ∛4| ≤ 0.0034, |η - 1/2| ≤ 0.0016` of `near_equal_unequal_index.py`
   that the general weighted Jensen bound + pole potential identity force `16 < C`.
3. **Body-Label Permutation Invariance & Exhaustive Five-Stratum Mass Classification
   (`newtonian_perm_reduction`, `four_body_mass_strata_exhaustion`, `manuscript/main.tex` Section `sec:proof-of-main-theorem`):**
   Proves that permuting body labels `σ : Equiv.Perm (Fin n)` preserves Newtonian solutions, center
   of mass, moment of inertia, potential energy, and relative equilibria, and proves via
   `Tuple.sort` that every 4-body mass vector maps under a permutation to one of the five canonical
   ordered strata: `(a,a,a,a)`, `(a,a,a,b)`, `(a,a,b,b)` (`a < b`), `(a,a,b,c)` (`b < c`), or
   `(a < b < c < d)`.
4. **Two-Orientation Pole Cancellation & Partition-Overlap Obstructions
   (`two_orientation_pole_cancellation_obstruction`,
   `distinct_partitions_equal_slow_pairs_force_triple`, `manuscript/main.tex`
   Section `sec:two-unequal-index-orientations`):**
   Proves that leading `F_P` pole cancellation forces `m₃(m₀ - m₁) = 2 m₁ m₂`, `0 < L < M`, and
   `q² = -β² M / L < -β²`, contradicting all three nonuniform fast-resonance amplitude squares, and
   proves that equal-mass slow pairs on two distinct partitions share a body and force three equal
   masses.
5. **Distinct-Mass Invariant Ordering & Balanced-Tie Search-Window Bounds
   (`partition_pairVal_product_strict_anti`, `doubly_oriented_partition_must_be_outer`,
   `balanced_gamma_gap_bounds`, `balanced_tie_window_bounds`, `manuscript/main.tex`
   Sections `sec:three-partition-tie` & `sec:distinct-mass-exclusion`):**
   Proves strict pair-value monotonicity, strict decrease of partition pair-value products across
   `ab|cd`, `ac|bd`, `ad|bc`, uniqueness of `ad|bc` as the sole partition admitting equal
   orientation invariants, and the exact a priori search-window enclosures `1.0013 < x < 1.0032`,
   `1.584 ≤ ∛4 x / y ≤ 1.588`, and `1 < x y < 1.0063` used by `balanced_tie_exclusion.py`.
-/

namespace Saari

open scoped BigOperators
open Finset Set

/-! ## 1. General `n`-Body Weighted Jensen Inequality (`I U² ≥ W³ / M`) -/

/-- Sum of unordered pairwise mass products `W(m) = (1/2) ∑ᵢ ∑_{j ≠ i} mᵢ mⱼ = ∑_{i < j} mᵢ mⱼ`. -/
noncomputable def pairMassWeightSum {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j

lemma pairMassWeightSum_pos {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    0 < pairMassWeightSum m := by
  have : NeZero n := ⟨by omega⟩
  unfold pairMassWeightSum
  apply mul_pos (by norm_num)
  apply sum_pos _ univ_nonempty
  intro i _
  have hcard : (univ.erase i).Nonempty := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    by_cases hi : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, mem_erase.mpr ⟨by rw [hi]; exact h01.symm, mem_univ _⟩⟩
    · exact ⟨⟨0, by omega⟩, mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩⟩
  exact sum_pos (fun j _ => mul_pos (hm i) (hm j)) hcard

lemma pairMassWeightSum_four_eq (m : Fin 4 → ℝ) :
    pairMassWeightSum m =
      m 0 * m 1 + m 0 * m 2 + m 0 * m 3 + m 1 * m 2 + m 1 * m 3 + m 2 * m 3 := by
  unfold pairMassWeightSum
  have herase : ∀ i : Fin 4,
      (∑ j ∈ univ.erase i, m i * m j) = ∑ j : Fin 4, if j = i then 0 else m i * m j := by
    intro i
    rw [← sum_erase_add univ (fun j => if j = i then 0 else m i * m j) (mem_univ i)]
    simp only [↓reduceIte, add_zero]
    exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
  simp_rw [herase, Fin.sum_univ_four]
  simp
  ring

/-- **General `n`-Body Weighted Jensen Inequality (`manuscript/main.tex` Section `sec:finite-exception-saari`, `0 sorry`):**
For any `n ≥ 2` bodies with positive masses `mᵢ > 0`, gravitational constant `G > 0`, and any
collision-free configuration `z : Fin n → ℂ`,
`G² · pairMassWeightSum(m)³ ≤ totalMass(m) · momentOfInertiaC(m, z) · potentialEnergyC(G, m, z)²`. -/
theorem weighted_jensen_K_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {G : ℝ} {m : Fin n → ℝ} (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (z : Fin n → ℂ) (hcoll : Function.Injective z) :
    G ^ 2 * (pairMassWeightSum m) ^ 3 ≤
      totalMass m * momentOfInertiaC m z * potentialEnergyC G m z ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hM_pos : 0 < totalMass m := totalMass_pos hm
  have hW_pos : 0 < pairMassWeightSum m := pairMassWeightSum_pos hn hm
  let c := centerOfMassC m z
  let z₀ : Fin n → ℂ := fun i => z i - c
  have hM_c : (totalMass m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have hc₀ : centerOfMassC m z₀ = 0 := by
    dsimp only [centerOfMassC, z₀, c]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum]
    have htm : (∑ i, m i) = totalMass m := rfl
    rw [htm, mul_inv_cancel_left₀ hM_c, sub_self]
  have hI_eq : momentOfInertiaC m z₀ = momentOfInertiaC m z := by
    change (∑ i, m i * ‖z₀ i - centerOfMassC m z₀‖ ^ 2) =
      ∑ i, m i * ‖z i - centerOfMassC m z‖ ^ 2
    rw [hc₀]
    refine sum_congr rfl fun i _ => by dsimp [z₀, c]; rw [sub_zero]
  have hU_eq : potentialEnergyC G m z₀ = potentialEnergyC G m z := by
    unfold potentialEnergyC
    congr 1; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hd : z₀ j - z₀ i = z j - z i := by dsimp [z₀]; ring
    rw [hd]
  let U := potentialEnergyC G m z
  have hU_pos : 0 < U := by
    dsimp [U]; unfold potentialEnergyC
    apply mul_pos (by norm_num)
    apply sum_pos _ univ_nonempty
    intro i _
    have hcard : (univ.erase i).Nonempty := by
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      by_cases hi : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, mem_erase.mpr ⟨by rw [hi]; exact h01.symm, mem_univ _⟩⟩
      · exact ⟨⟨0, by omega⟩, mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩⟩
    apply sum_pos _ hcard
    intro j hj
    have hne : z j - z i ≠ 0 := sub_ne_zero.mpr fun heq =>
      (ne_of_mem_erase hj) (hcoll heq)
    have hr : 0 < ‖z j - z i‖ := norm_pos_iff.mpr hne
    exact mul_pos (mul_pos (mul_pos hG (hm i)) (hm j)) (inv_pos.mpr hr)
  -- Pointwise cubic AM-GM / Jensen tangent inequality:
  -- For r > 0, s = G * W / U > 0:
  -- 0 ≤ (r - s)^2 * (r + 2*s) / r = r^2 + 2 * s^3 * r⁻¹ - 3 * s^2
  let s : ℝ := G * pairMassWeightSum m / U
  have hs_pos : 0 < s := div_pos (mul_pos hG hW_pos) hU_pos
  have hedge : ∀ i : Fin n, ∀ j ∈ univ.erase i,
      m i * m j * (3 * s ^ 2) ≤
        m i * m j * ‖z₀ j - z₀ i‖ ^ 2 + 2 * s ^ 3 * (m i * m j * (‖z₀ j - z₀ i‖)⁻¹) := by
    intro i j hj
    have hd : z₀ j - z₀ i = z j - z i := by dsimp [z₀]; ring
    set r := ‖z₀ j - z₀ i‖
    have hr : 0 < r := by
      dsimp [r]; rw [hd]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => (ne_of_mem_erase hj) (hcoll heq))
    have hnn : 0 ≤ (r - s) ^ 2 * (r + 2 * s) / r :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hr.le
    have hid : r ^ 2 + 2 * s ^ 3 * r⁻¹ - 3 * s ^ 2 = (r - s) ^ 2 * (r + 2 * s) / r := by
      field_simp [hr.ne']; ring
    have h1 : 3 * s ^ 2 ≤ r ^ 2 + 2 * s ^ 3 * r⁻¹ := by linarith
    have hmij : 0 ≤ m i * m j := mul_nonneg (hm i).le (hm j).le
    have hmul := mul_le_mul_of_nonneg_left h1 hmij
    linarith
  have hsum_ineq :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (3 * s ^ 2)) ≤
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        (m i * m j * ‖z₀ j - z₀ i‖ ^ 2 + 2 * s ^ 3 * (m i * m j * (‖z₀ j - z₀ i‖)⁻¹))) :=
    sum_le_sum fun i _ => sum_le_sum (hedge i)
  have hlhs : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (3 * s ^ 2)) =
      6 * s ^ 2 * pairMassWeightSum m := by
    have h1 : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (3 * s ^ 2)) =
        (3 * s ^ 2) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [h1]; unfold pairMassWeightSum; ring
  have hlag_erase : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * ‖z₀ j - z₀ i‖ ^ 2) =
      2 * totalMass m * momentOfInertiaC m z := by
    have hfull := weighted_lagrange_identity hM_pos.ne' hc₀
    rw [hI_eq] at hfull
    rw [← hfull]
    refine sum_congr rfl fun i _ => ?_
    have hadd := sum_erase_add univ (fun j => m i * m j * ‖z₀ j - z₀ i‖ ^ 2) (mem_univ i)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hadd
    exact hadd
  have hpot_erase : (∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (‖z₀ j - z₀ i‖)⁻¹) =
      2 * U / G := by
    have hU₀ : U = potentialEnergyC G m z₀ := hU_eq.symm
    have hsumG : (∑ i : Fin n, ∑ j ∈ univ.erase i, G * m i * m j * (‖z₀ j - z₀ i‖)⁻¹) =
        G * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (‖z₀ j - z₀ i‖)⁻¹ := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    have hexp : potentialEnergyC G m z₀ =
        (G / 2) * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j * (‖z₀ j - z₀ i‖)⁻¹ := by
      unfold potentialEnergyC
      rw [hsumG]; ring
    rw [← hU₀] at hexp
    field_simp [hG.ne'] at hexp ⊢
    linarith
  have hrhs :
      (∑ i : Fin n, ∑ j ∈ univ.erase i,
        (m i * m j * ‖z₀ j - z₀ i‖ ^ 2 + 2 * s ^ 3 * (m i * m j * (‖z₀ j - z₀ i‖)⁻¹))) =
      2 * totalMass m * momentOfInertiaC m z + 4 * s ^ 3 * U / G := by
    simp_rw [sum_add_distrib, ← mul_sum]
    rw [hlag_erase, hpot_erase]
    ring
  rw [hlhs, hrhs] at hsum_ineq
  have hkey : 2 * s ^ 2 * pairMassWeightSum m ≤ 2 * totalMass m * momentOfInertiaC m z := by
    have hs_rel : 4 * s ^ 3 * U / G = 4 * s ^ 2 * pairMassWeightSum m := by
      dsimp [s]; field_simp [hU_pos.ne', hG.ne']
    linarith
  have hmulU : 2 * U ^ 2 * (s ^ 2 * pairMassWeightSum m) ≤
      2 * U ^ 2 * (totalMass m * momentOfInertiaC m z) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs_eval : 2 * U ^ 2 * (s ^ 2 * pairMassWeightSum m) =
      2 * G ^ 2 * (pairMassWeightSum m) ^ 3 := by
    dsimp [s]; field_simp [hU_pos.ne']
  linarith

/-! ## 2. Exact Positive Cube Roots via IVT & Certified `16 < C` Near-Equal Box Bound -/

private lemma exists_pos_cube_eq {x : ℝ} (hx : 0 < x) : ∃ r : ℝ, 0 < r ∧ r ^ 3 = x := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3) (Icc 0 (x + 1)) :=
    (continuous_pow 3).continuousOn
  have hle : 0 ≤ x + 1 := by linarith
  have hmem : x ∈ Icc ((0 : ℝ) ^ 3) ((x + 1) ^ 3) := by
    refine ⟨by norm_num; exact hx.le, ?_⟩
    have hexp : (x + 1) ^ 3 - x = x ^ 3 + 3 * x ^ 2 + 2 * x + 1 := by ring
    nlinarith [sq_nonneg x, pow_pos hx 3]
  rcases intermediate_value_Icc hle hcont hmem with ⟨r, hrIcc, hr3⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hrIcc.1 with rfl | hpos
    · norm_num at hr3; linarith
    · exact hpos
  exact ⟨r, hr_pos, hr3⟩

/-- Positive real cube root `∛x` for `x > 0` (constructed directly via IVT, free of `Real.rpow`). -/
noncomputable def posCbrt (x : ℝ) (hx : 0 < x) : ℝ :=
  Classical.choose (exists_pos_cube_eq hx)

lemma posCbrt_pos {x : ℝ} (hx : 0 < x) : 0 < posCbrt x hx :=
  (Classical.choose_spec (exists_pos_cube_eq hx)).1

lemma posCbrt_cubed {x : ℝ} (hx : 0 < x) : (posCbrt x hx) ^ 3 = x :=
  (Classical.choose_spec (exists_pos_cube_eq hx)).2

lemma pos_lt_iff_cube_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a < b ↔ a ^ 3 < b ^ 3 := by
  constructor
  · intro hab
    have hid : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    have hpos : 0 < (b - a) * (b ^ 2 + b * a + a ^ 2) :=
      mul_pos (sub_pos.mpr hab) (by positivity)
    linarith
  · intro hcube
    by_contra hge
    have hle : b ≤ a := not_lt.mp hge
    have hid : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    have hnn : 0 ≤ (a - b) * (a ^ 2 + a * b + b ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    linarith

lemma posCbrt_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posCbrt x hx < posCbrt y hy ↔ x < y := by
  rw [pos_lt_iff_cube_lt (posCbrt_pos hx) (posCbrt_pos hy),
      posCbrt_cubed hx, posCbrt_cubed hy]

lemma posCbrt_eq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posCbrt x hx = posCbrt y hy ↔ x = y := by
  constructor
  · intro h
    have hc := congrArg (fun t => t ^ 3) h
    simpa [posCbrt_cubed hx, posCbrt_cubed hy] using hc
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt ((posCbrt_lt_iff hx hy).mp hlt)) h
    · exact (ne_of_gt ((posCbrt_lt_iff hy hx).mp hgt)) h

/-- Exact positive real cube root of `2`: `z = ∛2`. -/
noncomputable def cubeRootTwo : ℝ :=
  posCbrt 2 (by norm_num)

lemma cubeRootTwo_pos : 0 < cubeRootTwo :=
  posCbrt_pos (by norm_num)

lemma cubeRootTwo_cubed : cubeRootTwo ^ 3 = 2 :=
  posCbrt_cubed (by norm_num)

/-- Tight rational enclosure `1.259921 < ∛2 < 1.259922` and `1.5874009 < ∛4 < 1.5874035`. -/
lemma cubeRootTwo_bounds :
    (1259921 / 1000000 : ℝ) < cubeRootTwo ∧
    cubeRootTwo < (1259922 / 1000000 : ℝ) ∧
    (15874009 / 10000000 : ℝ) < cubeRootTwo ^ 2 ∧
    cubeRootTwo ^ 2 < (15874035 / 10000000 : ℝ) := by
  have hz_pos : 0 < cubeRootTwo := cubeRootTwo_pos
  have hz3 : cubeRootTwo ^ 3 = 2 := cubeRootTwo_cubed
  have hlo : (1259921 / 1000000 : ℝ) < cubeRootTwo := by
    rw [pos_lt_iff_cube_lt (by norm_num) hz_pos, hz3]
    norm_num
  have hhi : cubeRootTwo < (1259922 / 1000000 : ℝ) := by
    rw [pos_lt_iff_cube_lt hz_pos (by norm_num), hz3]
    norm_num
  refine ⟨hlo, hhi, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Normalized four-body mass vector `(1, λ², (1 - η) M_B, η M_B)` of `near_equal_unequal_index.py`
(`manuscript/main.tex` Section `sec:finite-exception-saari`). -/
noncomputable def nearEqualMassVec (lam beta eta : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => lam ^ 2
  | 2 => (1 - eta) * (beta ^ 3 * (1 + lam ^ 2) / 4)
  | 3 => eta * (beta ^ 3 * (1 + lam ^ 2) / 4)

/-- **Certified Physical Center Bound `16 < C` on the Entire 256-Box Near-Equal Domain
(`manuscript/main.tex` Section `sec:finite-exception-saari` & `near_equal_unequal_index.py` L167, `0 sorry`):**
Across the entire parameter box `|λ - 1| ≤ 0.0032`, `|β - ∛4| ≤ 0.0034`, `|η - 1/2| ≤ 0.0016`,
for normalized masses `nearEqualMassVec lam beta eta`, limiting pole potential
`U = λ² + m₂ m₃ / β`, binary inertias `I_{A,0}, I_{B,0}`, center reduced mass
`μ = M_A M_B / (M_A + M_B)`, and any inertia `I = I_{A,0} + I_{B,0} + μ C` satisfying the
weighted Jensen bound `W³ ≤ M · I · U²`, the center constant strictly satisfies `16 < C`. -/
theorem near_equal_box_center_gt_16
    {lam beta eta I C : ℝ}
    (hlam : |lam - 1| ≤ 32 / 10000)
    (hbeta : |beta - cubeRootTwo ^ 2| ≤ 34 / 10000)
    (heta : |eta - 1 / 2| ≤ 16 / 10000)
    (hJensen :
      let m := nearEqualMassVec lam beta eta
      let M_A := 1 + lam ^ 2
      let M_B := beta ^ 3 * M_A / 4
      let U := lam ^ 2 + m 2 * m 3 / beta
      (pairMassWeightSum m) ^ 3 ≤ (M_A + M_B) * I * U ^ 2)
    (hI_decomp :
      let M_A := 1 + lam ^ 2
      let M_B := beta ^ 3 * M_A / 4
      let I_A := lam ^ 2 / M_A
      let I_B := eta * (1 - eta) * M_B * beta ^ 2
      let mu := M_A * M_B / (M_A + M_B)
      I = I_A + I_B + mu * C) :
    16 < C := by
  rcases cubeRootTwo_bounds with ⟨_, _, hcbrt4_lo, hcbrt4_hi⟩
  rcases abs_le.mp hlam with ⟨hlam_lo_sub, hlam_hi_sub⟩
  rcases abs_le.mp hbeta with ⟨hbeta_lo_sub, hbeta_hi_sub⟩
  rcases abs_le.mp heta with ⟨heta_lo_sub, heta_hi_sub⟩
  have hlam_lo : (9968 / 10000 : ℝ) ≤ lam := by linarith only [hlam_lo_sub]
  have hlam_hi : lam ≤ (10032 / 10000 : ℝ) := by linarith only [hlam_hi_sub]
  have hbeta_lo : (1584 / 1000 : ℝ) ≤ beta := by linarith only [hbeta_lo_sub, hcbrt4_lo]
  have hbeta_hi : beta ≤ (159081 / 100000 : ℝ) := by linarith only [hbeta_hi_sub, hcbrt4_hi]
  have heta_lo : (4984 / 10000 : ℝ) ≤ eta := by linarith only [heta_lo_sub]
  have heta_hi : eta ≤ (5016 / 10000 : ℝ) := by linarith only [heta_hi_sub]
  clear hlam hbeta heta hcbrt4_lo hcbrt4_hi hlam_lo_sub hlam_hi_sub
    hbeta_lo_sub hbeta_hi_sub heta_lo_sub heta_hi_sub
  have heta_prod : eta * (1 - eta) ≤ (1 / 4 : ℝ) := by
    have hsq := sq_nonneg (eta - 1 / 2)
    linarith only [hsq, show (eta - 1 / 2) ^ 2 = eta ^ 2 - eta + 1 / 4 by ring,
      show eta * (1 - eta) = eta - eta ^ 2 by ring]
  have hlam2_lo : (9936 / 10000 : ℝ) ≤ lam ^ 2 := by
    have h := mul_le_mul hlam_lo hlam_lo (by norm_num) (by linarith only [hlam_lo])
    linarith only [h, show lam * lam = lam ^ 2 by ring]
  have hlam2_hi : lam ^ 2 ≤ (10065 / 10000 : ℝ) := by
    have h := mul_le_mul hlam_hi hlam_hi (by linarith only [hlam_lo]) (by norm_num)
    linarith only [h, show lam * lam = lam ^ 2 by ring]
  have hbeta2_lo : (2509 / 1000 : ℝ) ≤ beta ^ 2 := by
    have h := mul_le_mul hbeta_lo hbeta_lo (by norm_num) (by linarith only [hbeta_lo])
    linarith only [h, show beta * beta = beta ^ 2 by ring]
  have hbeta2_hi : beta ^ 2 ≤ (2531 / 1000 : ℝ) := by
    have h := mul_le_mul hbeta_hi hbeta_hi (by linarith only [hbeta_lo]) (by norm_num)
    linarith only [h, show beta * beta = beta ^ 2 by ring]
  have hbeta3_lo : (3974 / 1000 : ℝ) ≤ beta ^ 3 := by
    have h1 : (1584 / 1000 : ℝ) * (2509 / 1000 : ℝ) ≤ beta * beta ^ 2 :=
      mul_le_mul hbeta_lo hbeta2_lo (by norm_num) (by linarith only [hbeta_lo])
    linarith only [h1, show beta * beta ^ 2 = beta ^ 3 by ring]
  have hbeta3_hi : beta ^ 3 ≤ (4027 / 1000 : ℝ) := by
    have h1 : beta * beta ^ 2 ≤ (159081 / 100000 : ℝ) * (2531 / 1000 : ℝ) :=
      mul_le_mul hbeta_hi hbeta2_hi (by linarith only [hbeta2_lo]) (by norm_num)
    linarith only [h1, show beta * beta ^ 2 = beta ^ 3 by ring]
  change (pairMassWeightSum (nearEqualMassVec lam beta eta)) ^ 3 ≤
    (1 + lam ^ 2 + beta ^ 3 * (1 + lam ^ 2) / 4) * I *
      (lam ^ 2 + nearEqualMassVec lam beta eta 2 * nearEqualMassVec lam beta eta 3 / beta) ^ 2
    at hJensen
  change I = lam ^ 2 / (1 + lam ^ 2) +
    eta * (1 - eta) * (beta ^ 3 * (1 + lam ^ 2) / 4) * beta ^ 2 +
    (1 + lam ^ 2) * (beta ^ 3 * (1 + lam ^ 2) / 4) /
      (1 + lam ^ 2 + beta ^ 3 * (1 + lam ^ 2) / 4) * C at hI_decomp
  have hW_expand : pairMassWeightSum (nearEqualMassVec lam beta eta) =
      lam ^ 2 + (1 - eta) * (beta ^ 3 * (1 + lam ^ 2) / 4) +
      eta * (beta ^ 3 * (1 + lam ^ 2) / 4) +
      lam ^ 2 * ((1 - eta) * (beta ^ 3 * (1 + lam ^ 2) / 4)) +
      lam ^ 2 * (eta * (beta ^ 3 * (1 + lam ^ 2) / 4)) +
      ((1 - eta) * (beta ^ 3 * (1 + lam ^ 2) / 4)) *
        (eta * (beta ^ 3 * (1 + lam ^ 2) / 4)) := by
    rw [pairMassWeightSum_four_eq]
    dsimp [nearEqualMassVec]
    ring
  rw [hW_expand] at hJensen
  clear hW_expand
  dsimp [nearEqualMassVec] at hJensen
  generalize hMA_eq : 1 + lam ^ 2 = M_A at hJensen hI_decomp
  generalize hMB_eq : beta ^ 3 * M_A / 4 = M_B at hJensen hI_decomp
  generalize hm2_eq : (1 - eta) * M_B = m2 at hJensen
  generalize hm3_eq : eta * M_B = m3 at hJensen
  generalize hW_eq : lam ^ 2 + m2 + m3 + lam ^ 2 * m2 + lam ^ 2 * m3 + m2 * m3 = W at hJensen
  generalize hU_eq : lam ^ 2 + m2 * m3 / beta = U at hJensen
  generalize hIA_eq : lam ^ 2 / M_A = I_A at hI_decomp
  generalize hIB_eq : eta * (1 - eta) * M_B * beta ^ 2 = I_B at hI_decomp
  generalize hmu_eq : M_A * M_B / (M_A + M_B) = mu at hI_decomp
  have hMA_lo : (19936 / 10000 : ℝ) ≤ M_A := by linarith only [hMA_eq, hlam2_lo]
  have hMA_hi : M_A ≤ (20065 / 10000 : ℝ) := by linarith only [hMA_eq, hlam2_hi]
  have hMB_lo : (1980 / 1000 : ℝ) ≤ M_B := by
    have h1 : (3974 / 1000 : ℝ) * (19936 / 10000 : ℝ) ≤ beta ^ 3 * M_A :=
      mul_le_mul hbeta3_lo hMA_lo (by norm_num) (by linarith only [hbeta3_lo])
    linarith only [hMB_eq, h1]
  have hMB_hi : M_B ≤ (2021 / 1000 : ℝ) := by
    have h1 : beta ^ 3 * M_A ≤ (4027 / 1000 : ℝ) * (20065 / 10000 : ℝ) :=
      mul_le_mul hbeta3_hi hMA_hi (by linarith only [hMA_lo]) (by norm_num)
    linarith only [hMB_eq, h1]
  have hm2_lo : (986 / 1000 : ℝ) ≤ m2 := by
    have h1 : (4984 / 10000 : ℝ) * (1980 / 1000 : ℝ) ≤ (1 - eta) * M_B :=
      mul_le_mul (by linarith only [heta_hi]) hMB_lo (by norm_num) (by linarith only [heta_hi])
    linarith only [hm2_eq, h1]
  have hm3_lo : (986 / 1000 : ℝ) ≤ m3 := by
    have h1 : (4984 / 10000 : ℝ) * (1980 / 1000 : ℝ) ≤ eta * M_B :=
      mul_le_mul heta_lo hMB_lo (by norm_num) (by linarith only [heta_lo])
    linarith only [hm3_eq, h1]
  have hW_lo : (591 / 100 : ℝ) ≤ W := by
    have hW_rew : W = lam ^ 2 + M_B + lam ^ 2 * M_B + m2 * m3 := by
      rw [← hW_eq, ← hm2_eq, ← hm3_eq]; ring
    have hp_lMB : (9936 / 10000 : ℝ) * (1980 / 1000 : ℝ) ≤ lam ^ 2 * M_B :=
      mul_le_mul hlam2_lo hMB_lo (by norm_num) (by linarith only [hlam2_lo])
    have hp23 : (986 / 1000 : ℝ) * (986 / 1000 : ℝ) ≤ m2 * m3 :=
      mul_le_mul hm2_lo hm3_lo (by norm_num) (by linarith only [hm2_lo])
    linarith only [hW_rew, hlam2_lo, hMB_lo, hp_lMB, hp23]
  have hW3_lo : (206 / 1 : ℝ) ≤ W ^ 3 := by
    have h2 : (591 / 100 : ℝ) ^ 2 ≤ W ^ 2 := by
      have h := mul_le_mul hW_lo hW_lo (by norm_num) (by linarith only [hW_lo])
      linarith only [h, show W * W = W ^ 2 by ring]
    have h3 : (591 / 100 : ℝ) * (591 / 100 : ℝ) ^ 2 ≤ W * W ^ 2 :=
      mul_le_mul hW_lo h2 (by norm_num) (by linarith only [hW_lo])
    linarith only [h3, show W * W ^ 2 = W ^ 3 by ring]
  have hm23_hi : m2 * m3 ≤ (1022 / 1000 : ℝ) := by
    have heq : m2 * m3 = eta * (1 - eta) * M_B ^ 2 := by rw [← hm2_eq, ← hm3_eq]; ring
    have hMB2 : M_B ^ 2 ≤ (2021 / 1000 : ℝ) ^ 2 := by
      have h := mul_le_mul hMB_hi hMB_hi (by linarith only [hMB_lo]) (by norm_num)
      linarith only [h, show M_B * M_B = M_B ^ 2 by ring]
    have h1 : eta * (1 - eta) * M_B ^ 2 ≤ (1 / 4 : ℝ) * (2021 / 1000 : ℝ) ^ 2 :=
      mul_le_mul heta_prod hMB2 (sq_nonneg M_B) (by norm_num)
    linarith only [heq, h1]
  have hU_pos : 0 < U := by
    have hm23_pos : 0 < m2 * m3 :=
      mul_pos (by linarith only [hm2_lo]) (by linarith only [hm3_lo])
    have hdiv_pos : 0 < m2 * m3 / beta := div_pos hm23_pos (by linarith only [hbeta_lo])
    linarith only [hU_eq, hlam2_lo, hdiv_pos]
  have hU_hi : U ≤ (1652 / 1000 : ℝ) := by
    have hdiv : m2 * m3 / beta ≤ (1022 / 1000 : ℝ) / (1584 / 1000 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [hbeta_lo]) (by norm_num)]
      linarith only [hm23_hi, hbeta_lo]
    linarith only [hU_eq, hlam2_hi, hdiv]
  have hU2_hi : U ^ 2 ≤ (273 / 100 : ℝ) := by
    have h := mul_le_mul hU_hi hU_hi hU_pos.le (by norm_num)
    linarith only [h, show U * U = U ^ 2 by ring]
  have hM_sum_hi : M_A + M_B ≤ (4028 / 1000 : ℝ) := by linarith only [hMA_hi, hMB_hi]
  have hM_sum_pos : 0 < M_A + M_B := by linarith only [hMA_lo, hMB_lo]
  have hI_nonneg : 0 ≤ I := by
    have hpos_prod : 0 < (M_A + M_B) * U ^ 2 := mul_pos hM_sum_pos (sq_pos_of_pos hU_pos)
    have h1 : 0 ≤ I * ((M_A + M_B) * U ^ 2) := by
      linarith only [hW3_lo, hJensen, show (M_A + M_B) * I * U ^ 2 = I * ((M_A + M_B) * U ^ 2) by ring]
    exact nonneg_of_mul_nonneg_left h1 hpos_prod
  have hI_lo : (1873 / 100 : ℝ) < I := by
    have hprod_hi : (M_A + M_B) * U ^ 2 ≤ (4028 / 1000 : ℝ) * (273 / 100 : ℝ) :=
      mul_le_mul hM_sum_hi hU2_hi (sq_nonneg U) (by norm_num)
    have h1 : (206 : ℝ) ≤ I * ((4028 / 1000 : ℝ) * (273 / 100 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hprod_hi hI_nonneg
      linarith only [hW3_lo, hJensen, hm,
        show (M_A + M_B) * I * U ^ 2 = I * ((M_A + M_B) * U ^ 2) by ring]
    linarith only [h1]
  have hIA_hi : I_A ≤ (505 / 1000 : ℝ) := by
    rw [← hIA_eq, div_le_iff₀ (by linarith only [hMA_lo])]
    linarith only [hlam2_hi, hMA_lo]
  have hIB_hi : I_B ≤ (1280 / 1000 : ℝ) := by
    rw [← hIB_eq]
    have h1 : eta * (1 - eta) * M_B ≤ (1 / 4 : ℝ) * (2021 / 1000 : ℝ) :=
      mul_le_mul heta_prod hMB_hi (by linarith only [hMB_lo]) (by norm_num)
    have h2 : (eta * (1 - eta) * M_B) * beta ^ 2 ≤
        ((1 / 4 : ℝ) * (2021 / 1000 : ℝ)) * (2531 / 1000 : ℝ) :=
      mul_le_mul h1 hbeta2_hi (by linarith only [hbeta2_lo]) (by norm_num)
    linarith only [h2]
  have hmu_pos : 0 < mu := by
    rw [← hmu_eq]
    exact div_pos (mul_pos (by linarith only [hMA_lo]) (by linarith only [hMB_lo])) hM_sum_pos
  have hmu_hi : mu ≤ (1021 / 1000 : ℝ) := by
    rw [← hmu_eq, div_le_iff₀ hM_sum_pos]
    have h1 : M_A * M_B ≤ (20065 / 10000 : ℝ) * (2021 / 1000 : ℝ) :=
      mul_le_mul hMA_hi hMB_hi (by linarith only [hMB_lo]) (by norm_num)
    have h2 : (19936 / 10000 : ℝ) + (1980 / 1000 : ℝ) ≤ M_A + M_B := by
      linarith only [hMA_lo, hMB_lo]
    linarith only [h1, h2]
  have hmuC_lo : (1694 / 100 : ℝ) < mu * C := by
    linarith only [hI_decomp, hI_lo, hIA_hi, hIB_hi]
  have hC_pos : 0 < C := by
    by_contra hle
    have hC_np : C ≤ 0 := not_lt.mp hle
    have hm_np : mu * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu_pos.le hC_np
    linarith only [hmuC_lo, hm_np]
  by_contra hC_le
  have hle16 : C ≤ 16 := not_lt.mp hC_le
  have hprod_le : mu * C ≤ (1021 / 1000 : ℝ) * 16 :=
    mul_le_mul hmu_hi hle16 hC_pos.le (by norm_num)
  linarith only [hmuC_lo, hprod_le]

/-! ## 3. Body-Label Permutation Invariance & Exhaustive Five-Stratum Classification -/

/-- **Body-Label Permutation Reduction (`0 sorry`):**
Relabeling bodies by any `σ : Equiv.Perm (Fin n)` preserves `totalMass`, `centerOfMassC`,
`momentOfInertiaC`, `potentialEnergyC`, `IsNewtonianSolutionC`, and `IsRelativeEquilibriumC`. -/
theorem newtonian_perm_reduction {n : ℕ} (σ : Equiv.Perm (Fin n))
    {G : ℝ} {m : Fin n → ℝ} {a b : ℝ} {z w : ℝ → Fin n → ℂ}
    (hSol : IsNewtonianSolutionC G m a b z w) :
    let m' : Fin n → ℝ := fun i => m (σ i)
    let z' : ℝ → Fin n → ℂ := fun t i => z t (σ i)
    let w' : ℝ → Fin n → ℂ := fun t i => w t (σ i)
    totalMass m' = totalMass m ∧
      (∀ f : Fin n → ℂ, centerOfMassC m' (fun i => f (σ i)) = centerOfMassC m f) ∧
      (∀ f : Fin n → ℂ, momentOfInertiaC m' (fun i => f (σ i)) = momentOfInertiaC m f) ∧
      (∀ f : Fin n → ℂ, potentialEnergyC G m' (fun i => f (σ i)) = potentialEnergyC G m f) ∧
      IsNewtonianSolutionC G m' a b z' w' ∧
      (IsRelativeEquilibriumC m' a b z' ↔ IsRelativeEquilibriumC m a b z) := by
  intro m' z' w'
  have htot : totalMass m' = totalMass m := Equiv.sum_comp σ m
  have hcm : ∀ f : Fin n → ℂ, centerOfMassC m' (fun i => f (σ i)) = centerOfMassC m f := by
    intro f
    unfold centerOfMassC
    rw [htot]
    congr 1
    exact Equiv.sum_comp σ fun i => (m i : ℂ) * f i
  have hI : ∀ f : Fin n → ℂ, momentOfInertiaC m' (fun i => f (σ i)) = momentOfInertiaC m f := by
    intro f
    unfold momentOfInertiaC
    dsimp only
    rw [hcm f]
    exact Equiv.sum_comp σ fun i => m i * ‖f i - centerOfMassC m f‖ ^ 2
  have hU : ∀ f : Fin n → ℂ,
      potentialEnergyC G m' (fun i => f (σ i)) = potentialEnergyC G m f := by
    intro f
    unfold potentialEnergyC
    congr 1
    refine Equiv.sum_comp σ (fun i => ∑ j ∈ univ.erase i, G * m i * m j * (‖f j - f i‖)⁻¹)
      |>.symm.trans ?_ |> Eq.symm
    refine sum_congr rfl fun i _ => ?_
    have herase : ∀ (k : Fin n) (g : Fin n → ℝ),
        (∑ j ∈ univ.erase k, g j) = ∑ j : Fin n, if j = k then 0 else g j := by
      intro k g
      rw [← sum_erase_add univ (fun j => if j = k then 0 else g j) (mem_univ k)]
      simp only [↓reduceIte, add_zero]
      exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
    rw [herase, herase]
    refine (Equiv.sum_comp σ fun j =>
      if j = σ i then 0 else G * m (σ i) * m j * (‖f j - f (σ i)‖)⁻¹).symm.trans ?_
    refine sum_congr rfl fun j _ => ?_
    simp [σ.injective.eq_iff, m']
  have hacc : ∀ (f : Fin n → ℂ) (i : Fin n),
      newtonianAccelC G m' (fun j => f (σ j)) i = newtonianAccelC G m f (σ i) := by
    intro f i
    unfold newtonianAccelC
    congr 1
    have herase : ∀ (k : Fin n) (g : Fin n → ℂ),
        (∑ j ∈ univ.erase k, g j) = ∑ j : Fin n, if j = k then 0 else g j := by
      intro k g
      rw [← sum_erase_add univ (fun j => if j = k then 0 else g j) (mem_univ k)]
      simp only [↓reduceIte, add_zero]
      exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
    rw [herase, herase]
    refine (sum_congr rfl fun j _ => ?_).trans
      (Equiv.sum_comp σ fun j =>
        if j = σ i then 0 else ((m j / ‖f j - f (σ i)‖ ^ 3 : ℝ) : ℂ) * (f j - f (σ i)))
    simp [σ.injective.eq_iff, m']
  refine ⟨htot, hcm, hI, hU, ?_, ?_⟩
  · refine ⟨hSol.hab, hSol.hG, fun i => hSol.hm (σ i), ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact σ.injective (hSol.collisionFree t ht hij)
    · intro t ht i
      exact hSol.hasDeriv_pos t ht (σ i)
    · intro t ht i
      rw [hacc (z t) i]
      exact hSol.hasDeriv_vel t ht (σ i)
  · constructor
    · rintro ⟨t₀, ht₀, ω, hrot⟩
      refine ⟨t₀, ht₀, ω, fun t ht k => ?_⟩
      have hk := hrot t ht (σ.symm k)
      dsimp only [z'] at hk
      rw [hcm (z t), hcm (z t₀), σ.apply_symm_apply] at hk
      exact hk
    · rintro ⟨t₀, ht₀, ω, hrot⟩
      refine ⟨t₀, ht₀, ω, fun t ht i => ?_⟩
      dsimp only [z']
      rw [hcm (z t), hcm (z t₀)]
      exact hrot t ht (σ i)

/-- Canonical ordered 5-stratum classification of 4-body mass vectors (`manuscript/main.tex` Section `sec:proof-of-main-theorem`). -/
inductive FourBodyOrderedStratum (m : Fin 4 → ℝ) : Prop
  | equal : m 0 = m 1 → m 1 = m 2 → m 2 = m 3 → FourBodyOrderedStratum m
  | triple : m 0 = m 1 → m 1 = m 2 → m 2 ≠ m 3 → FourBodyOrderedStratum m
  | doubled : m 0 = m 1 → m 2 = m 3 → m 0 < m 2 → FourBodyOrderedStratum m
  | singleRepeated : m 0 = m 1 → m 0 ≠ m 2 → m 0 ≠ m 3 → m 2 < m 3 → FourBodyOrderedStratum m
  | distinctOrdered : m 0 < m 1 → m 1 < m 2 → m 2 < m 3 → FourBodyOrderedStratum m

/-- **Exhaustive Five-Stratum Positive-Mass Theorem (`manuscript/main.tex` Section `sec:proof-of-main-theorem`, `0 sorry`):**
Every four-body mass vector `m : Fin 4 → ℝ` maps via some label permutation `σ : Equiv.Perm (Fin 4)`
to one of the five canonical ordered strata of `FourBodyOrderedStratum`. -/
theorem four_body_mass_strata_exhaustion (m : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4), FourBodyOrderedStratum (fun i => m (σ i)) := by
  let τ : Equiv.Perm (Fin 4) := Tuple.sort m
  have hmono : Monotone (m ∘ τ) := Tuple.monotone_sort m
  have h01 : m (τ 0) ≤ m (τ 1) := hmono (by decide : (0 : Fin 4) ≤ 1)
  have h12 : m (τ 1) ≤ m (τ 2) := hmono (by decide : (1 : Fin 4) ≤ 2)
  have h23 : m (τ 2) ≤ m (τ 3) := hmono (by decide : (2 : Fin 4) ≤ 3)
  rcases eq_or_lt_of_le h01 with he01 | hlt01
  · rcases eq_or_lt_of_le h12 with he12 | hlt12
    · rcases eq_or_lt_of_le h23 with he23 | hlt23
      · exact ⟨τ, .equal he01 he12 he23⟩
      · exact ⟨τ, .triple he01 he12 hlt23.ne⟩
    · rcases eq_or_lt_of_le h23 with he23 | hlt23
      · exact ⟨τ, .doubled he01 he23 (he01.trans_lt hlt12)⟩
      · refine ⟨τ, .singleRepeated he01 (he01.trans_lt hlt12).ne ?_ hlt23⟩
        exact ((he01.trans_lt hlt12).trans hlt23).ne
  · rcases eq_or_lt_of_le h12 with he12 | hlt12
    · rcases eq_or_lt_of_le h23 with he23 | hlt23
      · -- m(τ 0) < m(τ 1) = m(τ 2) = m(τ 3): swap 0 and 3 to place triple first
        let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
        refine ⟨ρ.trans τ, .triple ?_ ?_ ?_⟩
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 3 := by decide
          have hρ1 : ρ 1 = 1 := by decide
          rw [hρ0, hρ1]; linarith
        · simp only [Equiv.trans_apply]
          have hρ1 : ρ 1 = 1 := by decide
          have hρ2 : ρ 2 = 2 := by decide
          rw [hρ1, hρ2]; exact he12
        · simp only [Equiv.trans_apply]
          have hρ2 : ρ 2 = 2 := by decide
          have hρ3 : ρ 3 = 0 := by decide
          rw [hρ2, hρ3]; linarith
      · -- m(τ 0) < m(τ 1) = m(τ 2) < m(τ 3): permute (0,1,2,3) ↦ (1,2,0,3)
        let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
        refine ⟨ρ.trans τ, .singleRepeated ?_ ?_ ?_ ?_⟩
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 1 := by decide
          have hρ1 : ρ 1 = 2 := by decide
          rw [hρ0, hρ1]; exact he12
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 1 := by decide
          have hρ2 : ρ 2 = 0 := by decide
          rw [hρ0, hρ2]; exact hlt01.ne'
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 1 := by decide
          have hρ3 : ρ 3 = 3 := by decide
          rw [hρ0, hρ3]; linarith
        · simp only [Equiv.trans_apply]
          have hρ2 : ρ 2 = 0 := by decide
          have hρ3 : ρ 3 = 3 := by decide
          rw [hρ2, hρ3]; linarith
    · rcases eq_or_lt_of_le h23 with he23 | hlt23
      · -- m(τ 0) < m(τ 1) < m(τ 2) = m(τ 3): permute (0,1,2,3) ↦ (2,3,0,1)
        let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
        refine ⟨ρ.trans τ, .singleRepeated ?_ ?_ ?_ ?_⟩
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 2 := by decide
          have hρ1 : ρ 1 = 3 := by decide
          rw [hρ0, hρ1]; exact he23
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 2 := by decide
          have hρ2 : ρ 2 = 0 := by decide
          rw [hρ0, hρ2]; linarith
        · simp only [Equiv.trans_apply]
          have hρ0 : ρ 0 = 2 := by decide
          have hρ3 : ρ 3 = 1 := by decide
          rw [hρ0, hρ3]; exact hlt12.ne'
        · simp only [Equiv.trans_apply]
          have hρ2 : ρ 2 = 0 := by decide
          have hρ3 : ρ 3 = 1 := by decide
          rw [hρ2, hρ3]; exact hlt01
      · exact ⟨τ, .distinctOrdered hlt01 hlt12 hlt23⟩

/-! ## 4. Two-Orientation Pole-Cancellation & Partition-Overlap Obstructions -/

/-- **Two-Orientation Pole-Cancellation & Nonuniform Resonance Obstruction
(`manuscript/main.tex` Section `sec:two-unequal-index-orientations`, `0 sorry`):**
At a second-orientation `Q`-pole, leading pole cancellation `w₃ = w₁ m₂ / m₀` of `F_P`
(`w₁ = 2 m₀ m₁ / (m₀ + m₁)`, `w₃ = m₂ m₃ / (m₂ + m₃)`) is equivalent to
`m₃ (m₀ - m₁) = 2 m₁ m₂`, forces `m₁ < m₀` and `0 < L < M`, and makes any second-pole-coefficient
root `L q + M β² / q = 0` satisfy `q² = -β² M / L < -β²` in `ℝ`, contradicting all three
nonuniform fast-resonance amplitude squares (`-β²/3`, `+β²/(3λ²)`, and nonreal
`-β²(1 - iλ³)/(3(1 + iλ⁵))`). -/
theorem two_orientation_pole_cancellation_obstruction
    {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {beta lam : ℝ} (hbeta : 0 < beta) (hlam : 0 < lam)
    {q : ℂ} (hq : q ≠ 0) :
    let w₁ := 2 * m 0 * m 1 / (m 0 + m 1)
    let w₃ := m 2 * m 3 / (m 2 + m 3)
    let L := w₁ * (m 3 - m 1 * m 2 / m 0) / (m 1 + m 3)
    let M := w₁
    (w₃ = w₁ * m 2 / m 0 ↔ m 3 * (m 0 - m 1) = 2 * m 1 * m 2) ∧
    (w₃ = w₁ * m 2 / m 0 →
      m 1 < m 0 ∧ 0 < L ∧ L < M ∧
      ((L : ℂ) * q + (M : ℂ) * ((beta : ℂ) ^ 2 / q) = 0 →
        q ^ 2 ≠ -((beta : ℂ) ^ 2) / 3 ∧
        q ^ 2 ≠ ((beta : ℂ) ^ 2) / (3 * (lam : ℂ) ^ 2) ∧
        q ^ 2 ≠ -((beta : ℂ) ^ 2) * (1 - Complex.I * (lam : ℂ) ^ 3) /
          (3 * (1 + Complex.I * (lam : ℂ) ^ 5)))) := by
  intro w₁ w₃ L M
  have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
  have hs01 : 0 < m 0 + m 1 := add_pos hm0 hm1
  have hs23 : 0 < m 2 + m 3 := add_pos hm2 hm3
  have hs13 : 0 < m 1 + m 3 := add_pos hm1 hm3
  have hw₁_pos : 0 < w₁ := div_pos (by positivity) hs01
  have hequiv : w₃ = w₁ * m 2 / m 0 ↔ m 3 * (m 0 - m 1) = 2 * m 1 * m 2 := by
    dsimp [w₁, w₃]
    constructor
    · intro h
      field_simp [hs01.ne', hs23.ne', hm0.ne', hm2.ne'] at h
      linear_combination h
    · intro h
      field_simp [hs01.ne', hs23.ne', hm0.ne', hm2.ne']
      linear_combination h
  refine ⟨hequiv, fun hcancel => ?_⟩
  have hrel : m 3 * (m 0 - m 1) = 2 * m 1 * m 2 := hequiv.mp hcancel
  have hm1_lt_m0 : m 1 < m 0 := by
    have hpos : 0 < m 3 * (m 0 - m 1) := by rw [hrel]; positivity
    have hd : 0 < m 0 - m 1 := (mul_pos_iff_of_pos_left hm3).mp hpos
    linarith
  have hnum_pos : 0 < m 3 - m 1 * m 2 / m 0 := by
    have hfac : m 3 - m 1 * m 2 / m 0 =
        (m 3 * (m 0 - m 1) + m 1 * m 3 - m 1 * m 2) / m 0 := by
      field_simp [hm0.ne']; ring
    have hfac2 : m 3 - m 1 * m 2 / m 0 = (m 1 * m 2 + m 1 * m 3) / m 0 := by
      rw [hfac, hrel]; ring
    rw [hfac2]
    positivity
  have hnum_lt : m 3 - m 1 * m 2 / m 0 < m 1 + m 3 := by
    have hpos_q : 0 < m 1 * m 2 / m 0 := by positivity
    linarith
  have hL_pos : 0 < L := div_pos (mul_pos hw₁_pos hnum_pos) hs13
  have hL_lt_M : L < M := by
    dsimp [L, M]
    rw [div_lt_iff₀ hs13]
    exact mul_lt_mul_of_pos_left hnum_lt hw₁_pos
  refine ⟨hm1_lt_m0, hL_pos, hL_lt_M, fun hq_eq => ?_⟩
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  have hq2_eq : q ^ 2 = -(((beta ^ 2 * M / L : ℝ)) : ℂ) := by
    have hmul := congrArg (fun z => z * q) hq_eq
    have h1 : ((L : ℂ) * q + (M : ℂ) * ((beta : ℂ) ^ 2 / q)) * q =
        (L : ℂ) * q ^ 2 + (M : ℂ) * (beta : ℂ) ^ 2 := by
      field_simp [hq]
    rw [h1, zero_mul] at hmul
    apply mul_left_cancel₀ hLc_ne
    push_cast
    field_simp [hLc_ne]
    linear_combination hmul
  have hre_lt : -(beta ^ 2 * M / L) < -beta ^ 2 := by
    have hgt : beta ^ 2 < beta ^ 2 * M / L := by
      rw [lt_div_iff₀ hL_pos]
      exact mul_lt_mul_of_pos_left hL_lt_M (sq_pos_of_pos hbeta)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rw [hq2_eq] at h1
    have hc : -((beta : ℂ) ^ 2) / 3 = (((-(beta ^ 2) / 3 : ℝ)) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_neg] at h1
    have hre := Complex.ofReal_injective h1
    nlinarith [sq_pos_of_pos hbeta]
  · intro h2
    rw [hq2_eq, ← Complex.ofReal_neg] at h2
    have hc : ((beta : ℂ) ^ 2 / (3 * (lam : ℂ) ^ 2)) =
        (((beta ^ 2 / (3 * lam ^ 2) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hc] at h2
    have hre := Complex.ofReal_injective h2
    have hpos_r : 0 < beta ^ 2 / (3 * lam ^ 2) := by positivity
    linarith [sq_pos_of_pos hbeta]
  · intro h3
    rw [hq2_eq, ← Complex.ofReal_neg] at h3
    have hden_ne : (3 * (1 + Complex.I * (lam : ℂ) ^ 5) : ℂ) ≠ 0 := by
      intro hz
      have hc : (3 * (1 + Complex.I * (lam : ℂ) ^ 5) : ℂ) =
          ⟨3, 3 * lam ^ 5⟩ := by
        apply Complex.ext <;> simp [pow_succ]
      rw [hc] at hz
      have him := congrArg Complex.im hz
      dsimp at him
      have hl5 : 0 < lam ^ 5 := pow_pos hlam 5
      linarith
    have hmul := congrArg (fun z => z * (3 * (1 + Complex.I * (lam : ℂ) ^ 5))) h3
    rw [div_mul_cancel₀ _ hden_ne] at hmul
    set r0 : ℝ := -(beta ^ 2 * M / L)
    have hlhs_c : (r0 : ℂ) * (3 * (1 + Complex.I * (lam : ℂ) ^ 5)) =
        ⟨3 * r0, 3 * r0 * lam ^ 5⟩ := by
      apply Complex.ext <;> simp [pow_succ] <;> ring
    have hrhs_c : -((beta : ℂ) ^ 2) * (1 - Complex.I * (lam : ℂ) ^ 3) =
        ⟨-(beta ^ 2), beta ^ 2 * lam ^ 3⟩ := by
      apply Complex.ext <;> simp [pow_succ]
    rw [hlhs_c, hrhs_c] at hmul
    have him := congrArg Complex.im hmul
    dsimp at him
    have hr0_neg : r0 < 0 := by linarith [sq_pos_of_pos hbeta]
    have hlhs_neg : 3 * r0 * lam ^ 5 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (pow_pos hlam 5)
    have hrhs_pos : 0 < beta ^ 2 * lam ^ 3 := mul_pos (sq_pos_of_pos hbeta) (pow_pos hlam 3)
    linarith

/-- HasEqualPairOnPartition `p m` holds when at least one of the two complementary 2-element
halves of partition `p : Fin 3` has equal masses (`manuscript/main.tex` Section `sec:two-unequal-index-orientations`). -/
def HasEqualPairOnPartition (m : Fin 4 → ℝ) : Fin 3 → Prop
  | 0 => m 0 = m 1 ∨ m 2 = m 3
  | 1 => m 0 = m 2 ∨ m 1 = m 3
  | 2 => m 0 = m 3 ∨ m 1 = m 2

/-- **Two-Partition Equal-Pair Overlap Theorem (`manuscript/main.tex` Section `sec:two-unequal-index-orientations`, `0 sorry`):**
If two distinct 2+2 partitions `p₁ ≠ p₂ : Fin 3` each contain an equal-mass pair, those pairs share
a body and force at least three of the four masses to agree. -/
theorem distinct_partitions_equal_slow_pairs_force_triple
    {m : Fin 4 → ℝ} {p₁ p₂ : Fin 3} (hp : p₁ ≠ p₂)
    (h₁ : HasEqualPairOnPartition m p₁) (h₂ : HasEqualPairOnPartition m p₂) :
    ∃ σ : Equiv.Perm (Fin 4), m (σ 0) = m (σ 1) ∧ m (σ 1) = m (σ 2) := by
  have htriple : (m 0 = m 1 ∧ m 1 = m 2) ∨ (m 0 = m 1 ∧ m 1 = m 3) ∨
      (m 0 = m 2 ∧ m 2 = m 3) ∨ (m 1 = m 2 ∧ m 2 = m 3) := by
    fin_cases p₁ <;> fin_cases p₂
    · exact False.elim (hp rfl)
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h01 | h23 <;> rcases h₂ with h02 | h13
      · exact Or.inl ⟨h01, h01.symm.trans h02⟩
      · exact Or.inr (Or.inl ⟨h01, h13⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h02, h23⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h13.trans h23.symm, h23⟩))
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h01 | h23 <;> rcases h₂ with h03 | h12
      · exact Or.inr (Or.inl ⟨h01, h01.symm.trans h03⟩)
      · exact Or.inl ⟨h01, h12⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h03.trans h23.symm, h23⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h12, h23⟩))
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h02 | h13 <;> rcases h₂ with h01 | h23
      · exact Or.inl ⟨h01, h01.symm.trans h02⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h02, h23⟩))
      · exact Or.inr (Or.inl ⟨h01, h13⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h13.trans h23.symm, h23⟩))
    · exact False.elim (hp rfl)
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h02 | h13 <;> rcases h₂ with h03 | h12
      · exact Or.inr (Or.inr (Or.inl ⟨h02, h02.symm.trans h03⟩))
      · exact Or.inl ⟨h02.trans h12.symm, h12⟩
      · exact Or.inr (Or.inl ⟨h03.trans h13.symm, h13⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h12, h12.symm.trans h13⟩))
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h03 | h12 <;> rcases h₂ with h01 | h23
      · exact Or.inr (Or.inl ⟨h01, h01.symm.trans h03⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h03.trans h23.symm, h23⟩))
      · exact Or.inl ⟨h01, h12⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h12, h23⟩))
    · dsimp [HasEqualPairOnPartition] at h₁ h₂
      rcases h₁ with h03 | h12 <;> rcases h₂ with h02 | h13
      · exact Or.inr (Or.inr (Or.inl ⟨h02, h02.symm.trans h03⟩))
      · exact Or.inr (Or.inl ⟨h03.trans h13.symm, h13⟩)
      · exact Or.inl ⟨h02.trans h12.symm, h12⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h12, h12.symm.trans h13⟩))
    · exact False.elim (hp rfl)
  rcases htriple with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, h1, h2⟩
  · refine ⟨Equiv.swap 2 3, ?_, ?_⟩
    · have a0 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
      have a1 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      rw [a0, a1]; exact h1
    · have a1 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      have a2 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
      rw [a1, a2]; exact h2
  · refine ⟨Equiv.swap 1 3, ?_, ?_⟩
    · have a0 : (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
      have a1 : (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
      rw [a0, a1]; exact h1.trans h2
    · have a1 : (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
      have a2 : (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 := by decide
      rw [a1, a2]; exact h2.symm
  · refine ⟨Equiv.swap 0 3, ?_, ?_⟩
    · have a0 : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 0 = 3 := by decide
      have a1 : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      rw [a0, a1]; exact (h1.trans h2).symm
    · have a1 : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      have a2 : (Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 2 = 2 := by decide
      rw [a1, a2]; exact h1

/-! ## 5. Distinct-Mass Invariant Ordering & Balanced-Tie Search-Window Enclosures -/

/-- Pair value `k(u, v) = u v / ∛(u + v)` (`manuscript/main.tex` Section `sec:three-partition-tie`). -/
noncomputable def pairVal (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : ℝ :=
  u * v / posCbrt (u + v) (add_pos hu hv)

lemma pairVal_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < pairVal u v hu hv :=
  div_pos (mul_pos hu hv) (posCbrt_pos (add_pos hu hv))

lemma pairVal_cubed {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (pairVal u v hu hv) ^ 3 = u ^ 3 * v ^ 3 / (u + v) := by
  unfold pairVal
  rw [div_pow, mul_pow, posCbrt_cubed (add_pos hu hv)]

/-- `k(u, v)` is strictly increasing in its second argument (`manuscript/main.tex` Section `sec:three-partition-tie`). -/
theorem pairVal_strict_mono_right {u v₁ v₂ : ℝ} (hu : 0 < u) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hlt : v₁ < v₂) :
    pairVal u v₁ hu hv₁ < pairVal u v₂ hu hv₂ := by
  rw [pos_lt_iff_cube_lt (pairVal_pos hu hv₁) (pairVal_pos hu hv₂),
      pairVal_cubed hu hv₁, pairVal_cubed hu hv₂,
      div_lt_div_iff₀ (add_pos hu hv₁) (add_pos hu hv₂)]
  have hdiff : u ^ 3 * v₂ ^ 3 * (u + v₁) - u ^ 3 * v₁ ^ 3 * (u + v₂) =
      u ^ 3 * (u * (v₂ - v₁) * (v₂ ^ 2 + v₂ * v₁ + v₁ ^ 2) +
        v₁ * v₂ * (v₂ - v₁) * (v₂ + v₁)) := by ring
  have hpos : 0 < u ^ 3 * (u * (v₂ - v₁) * (v₂ ^ 2 + v₂ * v₁ + v₁ ^ 2) +
      v₁ * v₂ * (v₂ - v₁) * (v₂ + v₁)) := by
    have hd : 0 < v₂ - v₁ := sub_pos.mpr hlt
    positivity
  linarith

/-- `k(u, v)` is symmetric (`k(u, v) = k(v, u)`). -/
lemma pairVal_symm {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    pairVal u v hu hv = pairVal v u hv hu := by
  unfold pairVal
  have h_eq : posCbrt (u + v) (add_pos hu hv) = posCbrt (v + u) (add_pos hv hu) :=
    (posCbrt_eq_iff (add_pos hu hv) (add_pos hv hu)).mpr (add_comm u v)
  rw [h_eq, mul_comm]

/-- `k(u, v)` is strictly increasing in its first argument. -/
theorem pairVal_strict_mono_left {u₁ u₂ v : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv : 0 < v)
    (hlt : u₁ < u₂) :
    pairVal u₁ v hu₁ hv < pairVal u₂ v hu₂ hv := by
  rw [pairVal_symm hu₁ hv, pairVal_symm hu₂ hv]
  exact pairVal_strict_mono_right hv hu₁ hu₂ hlt

/-- **Strict Decrease of Pair-Value Products Across `ab|cd`, `ac|bd`, `ad|bc`
(`manuscript/main.tex` Section `sec:three-partition-tie`, `0 sorry`):**
For `0 < a < b < c < d`, `k(a,d) k(b,c) < k(a,c) k(b,d) < k(a,b) k(c,d)`. -/
theorem partition_pairVal_product_strict_anti
    {a b c d : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) :
    let hb' : 0 < b := lt_trans ha hb
    let hc' : 0 < c := lt_trans hb' hc
    let hd' : 0 < d := lt_trans hc' hd
    pairVal a d ha hd' * pairVal b c hb' hc' < pairVal a c ha hc' * pairVal b d hb' hd' ∧
    pairVal a c ha hc' * pairVal b d hb' hd' < pairVal a b ha hb' * pairVal c d hc' hd' := by
  intro hb' hc' hd'
  have hp3_pos : 0 < pairVal a d ha hd' * pairVal b c hb' hc' :=
    mul_pos (pairVal_pos ha hd') (pairVal_pos hb' hc')
  have hp2_pos : 0 < pairVal a c ha hc' * pairVal b d hb' hd' :=
    mul_pos (pairVal_pos ha hc') (pairVal_pos hb' hd')
  have hp1_pos : 0 < pairVal a b ha hb' * pairVal c d hc' hd' :=
    mul_pos (pairVal_pos ha hb') (pairVal_pos hc' hd')
  have hnum_pos : 0 < (a * b * c * d) ^ 3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [pos_lt_iff_cube_lt hp3_pos hp2_pos, mul_pow, mul_pow,
        pairVal_cubed, pairVal_cubed, pairVal_cubed, pairVal_cubed]
    have hlhs : a ^ 3 * d ^ 3 / (a + d) * (b ^ 3 * c ^ 3 / (b + c)) =
        (a * b * c * d) ^ 3 / ((a + d) * (b + c)) := by
      rw [div_mul_div_comm]; congr 1; ring
    have hrhs : a ^ 3 * c ^ 3 / (a + c) * (b ^ 3 * d ^ 3 / (b + d)) =
        (a * b * c * d) ^ 3 / ((a + c) * (b + d)) := by
      rw [div_mul_div_comm]; congr 1; ring
    rw [hlhs, hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hden_lt : (a + c) * (b + d) < (a + d) * (b + c) := by
      have hid : (a + d) * (b + c) - (a + c) * (b + d) = (d - c) * (b - a) := by ring
      have hp : 0 < (d - c) * (b - a) := mul_pos (sub_pos.mpr hd) (sub_pos.mpr hb)
      linarith
    exact mul_lt_mul_of_pos_left hden_lt hnum_pos
  · rw [pos_lt_iff_cube_lt hp2_pos hp1_pos, mul_pow, mul_pow,
        pairVal_cubed, pairVal_cubed, pairVal_cubed, pairVal_cubed]
    have hlhs : a ^ 3 * c ^ 3 / (a + c) * (b ^ 3 * d ^ 3 / (b + d)) =
        (a * b * c * d) ^ 3 / ((a + c) * (b + d)) := by
      rw [div_mul_div_comm]; congr 1; ring
    have hrhs : a ^ 3 * b ^ 3 / (a + b) * (c ^ 3 * d ^ 3 / (c + d)) =
        (a * b * c * d) ^ 3 / ((a + b) * (c + d)) := by
      rw [div_mul_div_comm]; congr 1; ring
    rw [hlhs, hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hden_lt : (a + b) * (c + d) < (a + c) * (b + d) := by
      have hid : (a + c) * (b + d) - (a + b) * (c + d) = (c - b) * (d - a) := by ring
      have hp : 0 < (c - b) * (d - a) :=
        mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_trans (lt_trans hb hc) hd))
      linarith
    exact mul_lt_mul_of_pos_left hden_lt hnum_pos

/-- Unequal-index candidate invariant `F(x, y) = x³ + y³ + A x² y + B x y²`
with `A = (5/2) ∛2` and `B = 2 ∛4` (`manuscript/main.tex` Section `sec:three-partition-tie`). -/
noncomputable def unequalTieA : ℝ := (5 / 2 : ℝ) * cubeRootTwo
noncomputable def unequalTieB : ℝ := 2 * cubeRootTwo ^ 2

noncomputable def unequalInv (x y : ℝ) : ℝ :=
  x ^ 3 + y ^ 3 + unequalTieA * x ^ 2 * y + unequalTieB * x * y ^ 2

lemma unequalTie_coeff_bounds :
    3 < unequalTieA ∧ unequalTieA < unequalTieB ∧
    (249 / 10000 : ℝ) < unequalTieB - unequalTieA ∧
    unequalTieB - unequalTieA < (251 / 10000 : ℝ) ∧
    unequalTieA * unequalTieB = 10 := by
  rcases cubeRootTwo_bounds with ⟨hz_lo, hz_hi, hz2_lo, hz2_hi⟩
  unfold unequalTieA unequalTieB
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  calc (5 / 2 : ℝ) * cubeRootTwo * (2 * cubeRootTwo ^ 2)
    _ = 5 * cubeRootTwo ^ 3 := by ring
    _ = 10 := by rw [cubeRootTwo_cubed]; norm_num

/-- **Orientation Tie Uniqueness (`manuscript/main.tex` Section `sec:three-partition-tie`, `0 sorry`):**
For `0 < a < b < c < d`, `F(x, y) = F(y, x) ↔ x = y` (`x, y > 0`), so neither `ab|cd` nor `ac|bd`
can carry both orientations at a shared invariant value; only the outer partition `ad|bc` can be
doubly oriented (`k(a, d) = k(b, c)`). -/
theorem doubly_oriented_partition_must_be_outer
    {a b c d : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) :
    let hb' : 0 < b := lt_trans ha hb
    let hc' : 0 < c := lt_trans hb' hc
    let hd' : 0 < d := lt_trans hc' hd
    (∀ x > 0, ∀ y > 0, unequalInv x y = unequalInv y x ↔ x = y) ∧
    unequalInv (pairVal a b ha hb') (pairVal c d hc' hd') ≠
      unequalInv (pairVal c d hc' hd') (pairVal a b ha hb') ∧
    unequalInv (pairVal a c ha hc') (pairVal b d hb' hd') ≠
      unequalInv (pairVal b d hb' hd') (pairVal a c ha hc') := by
  intro hb' hc' hd'
  rcases unequalTie_coeff_bounds with ⟨_, hAB, _, _, _⟩
  have hBA_pos : 0 < unequalTieB - unequalTieA := sub_pos.mpr hAB
  have hiff : ∀ x > 0, ∀ y > 0, unequalInv x y = unequalInv y x ↔ x = y := by
    intro x hx y hy
    have hdiff : unequalInv x y - unequalInv y x =
        (unequalTieB - unequalTieA) * x * y * (y - x) := by
      unfold unequalInv; ring
    constructor
    · intro heq
      have hz : (unequalTieB - unequalTieA) * x * y * (y - x) = 0 := by linarith
      have hyx : y - x = 0 :=
        (mul_eq_zero.mp hz).resolve_left (mul_pos (mul_pos hBA_pos hx) hy).ne'
      linarith
    · intro hxy; rw [hxy]
  refine ⟨hiff, ?_, ?_⟩
  · intro heq
    have h1 := (hiff _ (pairVal_pos ha hb') _ (pairVal_pos hc' hd')).mp heq
    have hlt1 : pairVal a b ha hb' < pairVal c b hc' hb' :=
      pairVal_strict_mono_left ha hc' hb' (lt_trans hb hc)
    have hlt2 : pairVal c b hc' hb' < pairVal c d hc' hd' :=
      pairVal_strict_mono_right hc' hb' hd' (lt_trans hc hd)
    linarith
  · intro heq
    have h1 := (hiff _ (pairVal_pos ha hc') _ (pairVal_pos hb' hd')).mp heq
    have hlt1 : pairVal a c ha hc' < pairVal b c hb' hc' :=
      pairVal_strict_mono_left ha hb' hc' hb
    have hlt2 : pairVal b c hb' hc' < pairVal b d hb' hd' :=
      pairVal_strict_mono_right hb' hc' hd' hd
    linarith

/-- Symmetric ratio function `Γ(w) = w³ + w⁻³ + A w + B / w` (`manuscript/main.tex` Section `sec:three-partition-tie`). -/
noncomputable def gammaTie (w : ℝ) : ℝ :=
  w ^ 3 + w⁻¹ ^ 3 + unequalTieA * w + unequalTieB / w

/-- **Balanced-Tie Ratio Gap Bound (`manuscript/main.tex` Section `sec:three-partition-tie`, `0 sorry`):**
For `w > 1`, `Γ(w) - Γ(1) = ((w - 1) / w) ((w - 1)(A + (w + 1 + w⁻¹)²) - (B - A))`, and any
`w > 1` with `Γ(w) < Γ(1)` satisfies `w - 1 < 0.0021` and `w³ < 1.0063`. -/
theorem balanced_gamma_gap_bounds {w : ℝ} (hw : 1 < w) (hlt : gammaTie w < gammaTie 1) :
    gammaTie w - gammaTie 1 =
      ((w - 1) / w) * ((w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) -
        (unequalTieB - unequalTieA)) ∧
    w - 1 < (21 / 10000 : ℝ) ∧
    w ^ 3 < (10063 / 10000 : ℝ) := by
  have hw_pos : 0 < w := by linarith
  have hfac : gammaTie w - gammaTie 1 =
      ((w - 1) / w) * ((w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) -
        (unequalTieB - unequalTieA)) := by
    unfold gammaTie
    field_simp [hw_pos.ne']
    ring
  rcases cubeRootTwo_bounds with ⟨hz_lo, _, _, _⟩
  rcases unequalTie_coeff_bounds with ⟨_, _, _, hBA_hi, _⟩
  have hA_lo : (3149 / 1000 : ℝ) < unequalTieA := by
    unfold unequalTieA; linarith
  have h_amgm : 3 < w + 1 + w⁻¹ := by
    have h1 : w + 1 + w⁻¹ - 3 = (w - 1) ^ 2 / w := by field_simp [hw_pos.ne']; ring
    have hp : 0 < (w - 1) ^ 2 / w := div_pos (sq_pos_of_pos (sub_pos.mpr hw)) hw_pos
    linarith
  have hsq9 : 9 < (w + 1 + w⁻¹) ^ 2 := by nlinarith
  have hneg : (w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) - (unequalTieB - unequalTieA) < 0 := by
    have hprod_neg : ((w - 1) / w) *
        ((w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) - (unequalTieB - unequalTieA)) < 0 := by
      rw [← hfac]; linarith
    have hdiv_pos : 0 < (w - 1) / w := div_pos (sub_pos.mpr hw) hw_pos
    by_contra hge
    have hnn : 0 ≤ (w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) -
        (unequalTieB - unequalTieA) := not_lt.mp hge
    have hm := mul_nonneg hdiv_pos.le hnn
    linarith
  have hw_sub : w - 1 < (207 / 100000 : ℝ) := by
    have h1 : (w - 1) * (12149 / 1000 : ℝ) <
        (w - 1) * (unequalTieA + (w + 1 + w⁻¹) ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hw)
    linarith
  have hw_hi : w < (100207 / 100000 : ℝ) := by linarith
  have hw3 : w ^ 3 < (10063 / 10000 : ℝ) := by
    have h2 : w ^ 2 < (100207 / 100000 : ℝ) ^ 2 := by nlinarith
    have h3 : w * w ^ 2 < (100207 / 100000 : ℝ) * (100207 / 100000 : ℝ) ^ 2 :=
      mul_lt_mul hw_hi h2.le (sq_pos_of_pos hw_pos) (by norm_num)
    nlinarith
  exact ⟨hfac, by linarith, hw3⟩

/-- **Exact Outer Search-Window Enclosures for `balanced_tie_exclusion.py`
(`manuscript/main.tex` Section `sec:distinct-mass-exclusion`, `0 sorry`):**
From the balance equation `y²(1 + x l y) = x³(1 + l)` (`l = λ² ≥ 0`), ordered chart conditions
`1 < x`, `1 < y`, `x l y < 1` (`b = x l < c = 1/y < d = 1`), pair spread `x y < 1.0063`, and gap
bound `w > 1.0017` (`w⁶ = x³ y² (1 + l y) / (1 + l x)`), Lean certifies the exact search box
`1.0013 < x < 1.0032`, `1.584 ≤ ∛4 x / y ≤ 1.588`, and `1 < x y < 1.0063`. -/
theorem balanced_tie_window_bounds
    {x y l w : ℝ}
    (hx1 : 1 < x) (hy1 : 1 < y) (hl_nn : 0 ≤ l)
    (hord : x * l * y < 1)
    (hbal : y ^ 2 * (1 + x * l * y) = x ^ 3 * (1 + l))
    (hxy_hi : x * y < 10063 / 10000)
    (hw_lo : 10017 / 10000 < w)
    (hw6 : w ^ 6 = x ^ 3 * y ^ 2 * (1 + l * y) / (1 + l * x)) :
    x < y ∧ y ^ 2 ≤ x ^ 3 ∧ w ^ 2 < x * y ∧
    (10013 / 10000 : ℝ) < x ∧ x < (10032 / 10000 : ℝ) ∧
    (1584 / 1000 : ℝ) ≤ cubeRootTwo ^ 2 * x / y ∧
    cubeRootTwo ^ 2 * x / y ≤ (1588 / 1000 : ℝ) ∧
    1 < x * y ∧ x * y < (10063 / 10000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hw_pos : 0 < w := by linarith
  have hlx_lt : l * x < 1 := by
    have h1 : l * x * 1 ≤ l * x * y := mul_le_mul_of_nonneg_left hy1.le (by positivity)
    linarith
  -- Step 1: x < y from evaluating y^2 (1 + x l y) at y ≤ x
  have hx_lt_y : x < y := by
    by_contra hge
    have hy_le_x : y ≤ x := not_lt.mp hge
    have hy2_le : y ^ 2 ≤ x ^ 2 := by nlinarith
    have hpar_le : 1 + x * l * y ≤ 1 + l * x ^ 2 := by
      have hm : x * l * y ≤ x * l * x :=
        mul_le_mul_of_nonneg_left hy_le_x (by positivity)
      linarith
    have hprod_le : y ^ 2 * (1 + x * l * y) ≤ x ^ 2 * (1 + l * x ^ 2) :=
      mul_le_mul hy2_le hpar_le (by positivity) (by positivity)
    have hgap : 0 < x ^ 3 * (1 + l) - x ^ 2 * (1 + l * x ^ 2) := by
      have hid : x ^ 3 * (1 + l) - x ^ 2 * (1 + l * x ^ 2) =
          x ^ 2 * (x - 1) * (1 - l * x) := by ring
      rw [hid]
      exact mul_pos (mul_pos (sq_pos_of_pos hx_pos) (sub_pos.mpr hx1)) (sub_pos.mpr hlx_lt)
    linarith
  -- Step 2: y^2 ≤ x^3 from 1 + l ≤ 1 + x l y (since x * y > 1)
  have hxy_gt_1 : 1 < x * y := by nlinarith
  have hy2_le_x3 : y ^ 2 ≤ x ^ 3 := by
    have hpar_ge : 1 + l ≤ 1 + x * l * y := by
      have hm : l * 1 ≤ l * (x * y) := mul_le_mul_of_nonneg_left hxy_gt_1.le hl_nn
      linarith
    have h1 : y ^ 2 * (1 + l) ≤ y ^ 2 * (1 + x * l * y) :=
      mul_le_mul_of_nonneg_left hpar_ge (sq_nonneg y)
    rw [hbal] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  -- Step 3: w^2 < x * y via w^6 < (x * y)^3
  have hw2_lt_xy : w ^ 2 < x * y := by
    rw [pos_lt_iff_cube_lt (sq_pos_of_pos hw_pos) (mul_pos hx_pos hy_pos)]
    have hw6_eq : (w ^ 2) ^ 3 = w ^ 6 := by ring
    rw [hw6_eq, hw6]
    have hden_pos : 0 < 1 + l * x := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hid : (x * y) ^ 3 * (1 + l * x) - x ^ 3 * y ^ 2 * (1 + l * y) =
        x ^ 3 * y ^ 2 * ((y - 1) + l * y * (x - 1)) := by ring
    have hpos : 0 < x ^ 3 * y ^ 2 * ((y - 1) + l * y * (x - 1)) :=
      mul_pos (by positivity) (add_pos_of_pos_of_nonneg (sub_pos.mpr hy1)
        (mul_nonneg (mul_nonneg hl_nn hy_pos.le) (sub_nonneg.mpr hx1.le)))
    linarith
  -- Step 4: x < 1.0032 from x^2 < x * y < 1.0063 < 1.0032^2
  have hx_hi : x < (10032 / 10000 : ℝ) := by
    have hx2_lt : x ^ 2 < x * y := by nlinarith
    have hx2_bound : x ^ 2 < (10032 / 10000 : ℝ) ^ 2 := by linarith
    by_contra hge
    have hle : (10032 / 10000 : ℝ) ≤ x := not_lt.mp hge
    nlinarith
  -- Step 5: 1.0013 < x from (1.0017)^4 < w^4 < (x * y)^2 ≤ x^5
  have hx_lo : (10013 / 10000 : ℝ) < x := by
    have hw2_lo : (10017 / 10000 : ℝ) ^ 2 < w ^ 2 := by nlinarith
    have hw4_lo : (10017 / 10000 : ℝ) ^ 4 < (w ^ 2) ^ 2 := by
      have hm : (10017 / 10000 : ℝ) ^ 2 * (10017 / 10000 : ℝ) ^ 2 < w ^ 2 * w ^ 2 :=
        mul_lt_mul hw2_lo hw2_lo.le (by norm_num) (sq_nonneg w)
      nlinarith
    have hxy2_gt : (w ^ 2) ^ 2 < (x * y) ^ 2 := by nlinarith
    have hxy2_le_x5 : (x * y) ^ 2 ≤ x ^ 5 := by
      have h1 : x ^ 2 * y ^ 2 ≤ x ^ 2 * x ^ 3 :=
        mul_le_mul_of_nonneg_left hy2_le_x3 (sq_nonneg x)
      nlinarith
    have hx5_gt : (10013 / 10000 : ℝ) ^ 5 < x ^ 5 := by
      have hnum : (10013 / 10000 : ℝ) ^ 5 < (10017 / 10000 : ℝ) ^ 4 := by norm_num
      linarith
    by_contra hle
    have hx_le : x ≤ (10013 / 10000 : ℝ) := not_lt.mp hle
    have hx2_le : x ^ 2 ≤ (10013 / 10000 : ℝ) ^ 2 := by nlinarith
    have hx3_le : x ^ 3 ≤ (10013 / 10000 : ℝ) ^ 3 := by
      have hm := mul_le_mul hx_le hx2_le (sq_nonneg x) (by norm_num)
      nlinarith
    have hx5_le : x ^ 5 ≤ (10013 / 10000 : ℝ) ^ 5 := by
      have hm := mul_le_mul hx2_le hx3_le (by positivity) (by norm_num)
      nlinarith
    linarith
  -- Step 6: 1.584 ≤ ∛4 * x / y ≤ 1.588
  rcases cubeRootTwo_bounds with ⟨_, _, hz2_lo, hz2_hi⟩
  have hbeta_hi : cubeRootTwo ^ 2 * x / y ≤ (1588 / 1000 : ℝ) := by
    rw [div_le_iff₀ hy_pos]
    have h1 : cubeRootTwo ^ 2 * x ≤ (15874035 / 10000000 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hz2_hi.le hx_pos.le
    have h2 : (1588 / 1000 : ℝ) * x ≤ (1588 / 1000 : ℝ) * y :=
      mul_le_mul_of_nonneg_left hx_lt_y.le (by norm_num)
    linarith
  have hbeta_lo : (1584 / 1000 : ℝ) ≤ cubeRootTwo ^ 2 * x / y := by
    -- Since y^2 ≤ x^3 and x < 1.0032 < 1.0016^2, we have y < 1.0016 * x
    have hy_lt_ratio : y < (10016 / 10000 : ℝ) * x := by
      have hsq : y ^ 2 < ((10016 / 10000 : ℝ) * x) ^ 2 := by
        have hx_lt_sq : x < (10016 / 10000 : ℝ) ^ 2 := by
          have hn : (10032 / 10000 : ℝ) < (10016 / 10000 : ℝ) ^ 2 := by norm_num
          linarith
        have hm : x ^ 2 * x < x ^ 2 * (10016 / 10000 : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_left hx_lt_sq (sq_pos_of_pos hx_pos)
        nlinarith
      by_contra hge
      have hle : (10016 / 10000 : ℝ) * x ≤ y := not_lt.mp hge
      have hm := mul_le_mul hle hle (by positivity) hy_pos.le
      linarith
    rw [le_div_iff₀ hy_pos]
    have h1 : (1584 / 1000 : ℝ) * y ≤ (1584 / 1000 : ℝ) * ((10016 / 10000 : ℝ) * x) :=
      mul_le_mul_of_nonneg_left hy_lt_ratio.le (by norm_num)
    have h2 : (15874009 / 10000000 : ℝ) * x ≤ cubeRootTwo ^ 2 * x :=
      mul_le_mul_of_nonneg_right hz2_lo.le hx_pos.le
    linarith
  exact ⟨hx_lt_y, hy2_le_x3, hw2_lt_xy, hx_lo, hx_hi, hbeta_lo, hbeta_hi, hxy_gt_1, hxy_hi⟩

end Saari
