import Saari.EqualMassDimOne.TrueTripleJets

set_option autoImplicit true
set_option relaxedAutoImplicit true

open scoped BigOperators Polynomial PowerSeries LaurentSeries
open Finset

namespace Saari.EqualMass

/-! ## 3. Formal-Laurent Extraction from `FiniteInertialLaurentModel` (`0 sorry`) -/

def scaledSeq {κ : Type*} [Field κ] (c_z : κ) (f : LaurentSeries κ) (n : ℕ) : κ :=
  c_z ^ n * f.coeff (n : ℤ)

lemma scaledSeq_mul {κ : Type*} [Field κ] (c_z : κ) {A B : LaurentSeries κ}
    (hA : ((0 : ℤ) : WithTop ℤ) ≤ A.orderTop)
    (hB : ((0 : ℤ) : WithTop ℤ) ≤ B.orderTop) (d : ℕ) :
    scaledSeq c_z (A * B) d = cauchySeq (scaledSeq c_z A) (scaledSeq c_z B) d := by
  obtain ⟨gA, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries A).mp hA
  obtain ⟨gB, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries B).mp hB
  rw [cauchySeq, finSum_eq_sum_range]
  dsimp only [scaledSeq]
  rw [← map_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i gA * PowerSeries.coeff j gB) d,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : c_z ^ d = c_z ^ m * c_z ^ (d - m) := by rw [← pow_add, Nat.add_sub_of_le hm_le]
  rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff, hpow]
  ring

lemma circular_cartesian_dot_sum {κ : Type*} [Field κ] [CharZero κ]
    {i_κ : κ} (hi : i_κ ^ 2 = -1) (P M : ℕ → κ) (d : ℕ) :
    let X := fun k => (2 : κ)⁻¹ * (P k + M k)
    let Y := fun k => -(2 : κ)⁻¹ * i_κ * (P k - M k)
    finSum (fun m => X m * X (d - m) + Y m * Y (d - m)) d =
      finSum (fun m => P m * M (d - m)) d := by
  intro X Y
  rw [finSum_eq_sum_range, finSum_eq_sum_range]
  have hterm : ∀ m : ℕ,
      X m * X (d - m) + Y m * Y (d - m) =
        (2 : κ)⁻¹ * (P m * M (d - m)) + (2 : κ)⁻¹ * (P (d - m) * M m) := by
    intro m
    dsimp only [X, Y]
    linear_combination ((4 : κ)⁻¹ * (P m - M m) * (P (d - m) - M (d - m))) * hi
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have href : (∑ m ∈ Finset.range (d + 1), P (d - m) * M m) =
      ∑ m ∈ Finset.range (d + 1), P m * M (d - m) := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun m => P (d - m) * M m) (d + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h1 : d + 1 - 1 - m = d - m := by omega
    have h2 : d - (d - m) = m := by omega
    rw [h1, h2]
  rw [href]
  linear_combination

private def idx3 : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2

private def intEdge3 : Fin 3 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 3

private def extEdge3 : Fin 3 → Fin 6
  | 0 => 2
  | 1 => 4
  | 2 => 5

@[simp] private lemma edgeOfPair_tt_01 : edgeOfPair 0 1 = 0 := rfl
@[simp] private lemma edgeOfPair_tt_10 : edgeOfPair 1 0 = 0 := rfl
@[simp] private lemma edgeOfPair_tt_02 : edgeOfPair 0 2 = 1 := rfl
@[simp] private lemma edgeOfPair_tt_20 : edgeOfPair 2 0 = 1 := rfl
@[simp] private lemma edgeOfPair_tt_03 : edgeOfPair 0 3 = 2 := rfl
@[simp] private lemma edgeOfPair_tt_30 : edgeOfPair 3 0 = 2 := rfl
@[simp] private lemma edgeOfPair_tt_12 : edgeOfPair 1 2 = 3 := rfl
@[simp] private lemma edgeOfPair_tt_21 : edgeOfPair 2 1 = 3 := rfl
@[simp] private lemma edgeOfPair_tt_13 : edgeOfPair 1 3 = 4 := rfl
@[simp] private lemma edgeOfPair_tt_31 : edgeOfPair 3 1 = 4 := rfl
@[simp] private lemma edgeOfPair_tt_23 : edgeOfPair 2 3 = 5 := rfl
@[simp] private lemma edgeOfPair_tt_32 : edgeOfPair 3 2 = 5 := rfl

namespace FiniteInertialLaurentModel

section TrueTripleExclusion

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

private lemma tt_newton_unpack (M : FiniteInertialLaurentModel κ) :
    (M.Dt (M.Dt (M.qP 0)) =
      (M.r 0) ^ 3 * (M.qP 1 - M.qP 0) + (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) +
        (M.r 2) ^ 3 * (M.qP 3 - M.qP 0) ∧
     M.Dt (M.Dt (M.qP 1)) =
      -(M.r 0) ^ 3 * (M.qP 1 - M.qP 0) + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
        (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) ∧
     M.Dt (M.Dt (M.qP 2)) =
      -(M.r 1) ^ 3 * (M.qP 2 - M.qP 0) - (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
        (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) ∧
     M.Dt (M.Dt (M.qP 3)) =
      -(M.r 2) ^ 3 * (M.qP 3 - M.qP 0) - (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) -
        (M.r 5) ^ 3 * (M.qP 3 - M.qP 2)) ∧
    (M.Dt (M.Dt (M.qM 0)) =
      (M.r 0) ^ 3 * (M.qM 1 - M.qM 0) + (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) +
        (M.r 2) ^ 3 * (M.qM 3 - M.qM 0) ∧
     M.Dt (M.Dt (M.qM 1)) =
      -(M.r 0) ^ 3 * (M.qM 1 - M.qM 0) + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
        (M.r 4) ^ 3 * (M.qM 3 - M.qM 1) ∧
     M.Dt (M.Dt (M.qM 2)) =
      -(M.r 1) ^ 3 * (M.qM 2 - M.qM 0) - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
        (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) ∧
     M.Dt (M.Dt (M.qM 3)) =
      -(M.r 2) ^ 3 * (M.qM 3 - M.qM 0) - (M.r 4) ^ 3 * (M.qM 3 - M.qM 1) -
        (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
  have hgen : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      M.Dt (M.Dt (q 0)) =
        (M.r 0) ^ 3 * (q 1 - q 0) + (M.r 1) ^ 3 * (q 2 - q 0) + (M.r 2) ^ 3 * (q 3 - q 0) ∧
      M.Dt (M.Dt (q 1)) =
        -(M.r 0) ^ 3 * (q 1 - q 0) + (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) ∧
      M.Dt (M.Dt (q 2)) =
        -(M.r 1) ^ 3 * (q 2 - q 0) - (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 5) ^ 3 * (q 3 - q 2) ∧
      M.Dt (M.Dt (q 3)) =
        -(M.r 2) ^ 3 * (q 3 - q 0) - (M.r 4) ^ 3 * (q 3 - q 1) - (M.r 5) ^ 3 * (q 3 - q 2) := by
    intro q hNw
    have h0 := hNw 0; have h1 := hNw 1; have h2 := hNw 2; have h3 := hNw 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_tt_01, edgeOfPair_tt_10, edgeOfPair_tt_02, edgeOfPair_tt_20,
      edgeOfPair_tt_03, edgeOfPair_tt_30, edgeOfPair_tt_12, edgeOfPair_tt_21,
      edgeOfPair_tt_13, edgeOfPair_tt_31, edgeOfPair_tt_23, edgeOfPair_tt_32] at h0 h1 h2 h3
    exact ⟨by linear_combination h0, by linear_combination h1,
      by linear_combination h2, by linear_combination h3⟩
  exact ⟨hgen M.qP M.hNewton_plus, hgen M.qM M.hNewton_minus⟩

set_option maxHeartbeats 1200000 in
/-- **Exclusion of Normalized `k = 1` Finite Complex True-Triple Collisions (`0 sorry`):**
Rules out Branch A (`M0.m_t = 3`) of `FiniteInertialLaurentModel.three_or_more_zeros_classification`
over any algebraically closed `ℂ`-algebra field `κ`. -/
theorem no_normalized_true_triple [IsAlgClosed κ]
    (M0 : FiniteInertialLaurentModel κ)
    (hnorm : M0.IsNormalizedTime)
    (hmt : M0.m_t = 3)
    (hd0 : (M0.d 0).order = 2) (hd1 : (M0.d 1).order = 2) (hd3 : (M0.d 3).order = 2)
    (hd2 : (M0.d 2).order = 0) (hd4 : (M0.d 4).order = 0) (hd5 : (M0.d 5).order = 0)
    (hqP0 : (M0.qP 1 - M0.qP 0).order = 2)
    (hqP1 : (M0.qP 2 - M0.qP 0).order = 2)
    (_hqP3 : (M0.qP 2 - M0.qP 1).order = 2)
    (hqM0 : (M0.qM 1 - M0.qM 0).order = 2)
    (hqM1 : (M0.qM 2 - M0.qM 0).order = 2)
    (_hqM3 : (M0.qM 2 - M0.qM 1).order = 2)
    (hr0_cube : ((M0.r 0).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹)
    (hr1_cube : ((M0.r 1).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹)
    (hr3_cube : ((M0.r 3).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹)
    (hr_sum0 : (M0.r 0).coeff (-2) + (M0.r 1).coeff (-2) + (M0.r 3).coeff (-2) = 0) :
    False := by
  have hi_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  -- 1. Extract primitive cube root `ω` and rescaling constants `α_L, c_z`:
  let r0_lead : κ := (M0.r 0).coeff (-2)
  have hr0_ne : r0_lead ≠ 0 := fun h0 => by
    have hc := hr0_cube; change r0_lead ^ 3 = _ at hc
    rw [h0, zero_pow (by omega)] at hc
    exact (by norm_num : (0 : κ) ≠ (2 : κ) * (27 : κ)⁻¹) hc
  let ω : κ := (M0.r 1).coeff (-2) * r0_lead⁻¹
  let ω2' : κ := (M0.r 3).coeff (-2) * r0_lead⁻¹
  have hω_cube : ω ^ 3 = 1 := by
    dsimp only [ω, r0_lead]
    rw [mul_pow, inv_pow, hr1_cube, hr0_cube,
        mul_inv_cancel₀ (by norm_num : (2 : κ) * (27 : κ)⁻¹ ≠ 0)]
  have hω2'_cube : ω2' ^ 3 = 1 := by
    dsimp only [ω2', r0_lead]
    rw [mul_pow, inv_pow, hr3_cube, hr0_cube,
        mul_inv_cancel₀ (by norm_num : (2 : κ) * (27 : κ)⁻¹ ≠ 0)]
  have hω_sum : 1 + ω + ω2' = 0 := by
    apply mul_right_cancel₀ hr0_ne
    dsimp only [ω, ω2', r0_lead]
    rw [add_mul, add_mul, one_mul, zero_mul, inv_mul_cancel_right₀ hr0_ne,
        inv_mul_cancel_right₀ hr0_ne]
    exact hr_sum0
  have hω_ne_one : ω ≠ 1 := fun h1 => by
    have h2 : ω2' = -2 := by rw [h1] at hω_sum; linear_combination hω_sum
    rw [h2] at hω2'_cube
    norm_num at hω2'_cube
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne_one)
  have hr1_lead : (M0.r 1).coeff (-2) = ω * r0_lead := by
    dsimp only [ω]; rw [inv_mul_cancel_right₀ hr0_ne]
  have hr3_lead : (M0.r 3).coeff (-2) = ω ^ 2 * r0_lead := by
    have h2 : ω2' = ω ^ 2 := by linear_combination hω_sum - hω
    calc (M0.r 3).coeff (-2) = ω2' * r0_lead := by
          dsimp only [ω2']; rw [inv_mul_cancel_right₀ hr0_ne]
      _ = ω ^ 2 * r0_lead := by rw [h2]
  obtain ⟨α_L, hα_L_sq⟩ := IsAlgClosed.exists_pow_nat_eq ((3 : κ) * (4 : κ)⁻¹) (by omega : 0 < 2)
  have hα_L_ne : α_L ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hα_L_sq
    exact (by norm_num : (0 : κ) ≠ (3 : κ) * (4 : κ)⁻¹) hα_L_sq
  obtain ⟨c_z, hc_z_sq⟩ := IsAlgClosed.exists_pow_nat_eq (α_L⁻¹ * r0_lead) (by omega : 0 < 2)
  have hc_z_ne : c_z ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hc_z_sq
    exact mul_ne_zero (inv_ne_zero hα_L_ne) hr0_ne hc_z_sq.symm
  have hαc2 : α_L * c_z ^ 2 = r0_lead := by
    rw [hc_z_sq, mul_inv_cancel_left₀ hα_L_ne]
  have hα3c6 : α_L ^ 3 * c_z ^ 6 = (2 : κ) * (27 : κ)⁻¹ := by
    calc α_L ^ 3 * c_z ^ 6 = (α_L * c_z ^ 2) ^ 3 := by ring
      _ = (2 : κ) * (27 : κ)⁻¹ := by rw [hαc2]; exact hr0_cube
  -- 2. Cluster / exterior series `uP, uM, wP, wM` and order bounds:
  let uP : Fin 3 → LaurentSeries κ := fun i =>
    M0.qP (idx3 i) + (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * M0.qP 3
  let uM : Fin 3 → LaurentSeries κ := fun i =>
    M0.qM (idx3 i) + (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * M0.qM 3
  let wP : LaurentSeries κ := (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) * M0.qP 3
  let wM : LaurentSeries κ := (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) * M0.qM 3
  have hc3_L : (3 : LaurentSeries κ) * HahnSeries.C ((3 : κ)⁻¹) = 1 := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3, ← map_mul,
        mul_inv_cancel₀ (by norm_num), map_one]
  have hc43_L : (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) =
      1 + HahnSeries.C ((3 : κ)⁻¹) := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), ← map_add]; congr 1; norm_num
  have hsum_uP : uP 0 + uP 1 + uP 2 = 0 := by
    have hs := M0.sum_qP_eq_zero; rw [Fin.sum_univ_four] at hs
    dsimp only [uP, idx3]
    linear_combination hs + M0.qP 3 * hc3_L
  have hsum_uM : uM 0 + uM 1 + uM 2 = 0 := by
    have hs := M0.sum_qM_eq_zero; rw [Fin.sum_univ_four] at hs
    dsimp only [uM, idx3]
    linear_combination hs + M0.qM 3 * hc3_L
  have huP_diff : ∀ i j : Fin 3, uP j - uP i = M0.qP (idx3 j) - M0.qP (idx3 i) := fun i j => by
    dsimp only [uP]; ring
  have huM_diff : ∀ i j : Fin 3, uM j - uM i = M0.qM (idx3 j) - M0.qM (idx3 i) := fun i j => by
    dsimp only [uM]; ring
  have hwP_diff : ∀ i : Fin 3, wP - uP i = M0.qP 3 - M0.qP (idx3 i) := fun i => by
    dsimp only [wP, uP]; rw [hc43_L]; ring
  have hwM_diff : ∀ i : Fin 3, wM - uM i = M0.qM 3 - M0.qM (idx3 i) := fun i => by
    dsimp only [wM, uM]; rw [hc43_L]; ring
  have hinertia_u_w :
      uP 0 * uM 0 + uP 1 * uM 1 + uP 2 * uM 2 +
        (HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) : LaurentSeries κ) * (wP * wM) = 1 := by
    have hIn := M0.sum_qP_mul_qM_eq_one; rw [Fin.sum_univ_four] at hIn
    have hsP := M0.sum_qP_eq_zero; rw [Fin.sum_univ_four] at hsP
    have hsM := M0.sum_qM_eq_zero; rw [Fin.sum_univ_four] at hsM
    have hc_prod :
        (HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) : LaurentSeries κ) *
          (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹)) * (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹)) =
        1 + (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) + HahnSeries.C ((3 : κ)⁻¹) -
          (3 : LaurentSeries κ) * (HahnSeries.C ((3 : κ)⁻¹)) ^ 2 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          ← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3]
      simp only [← map_mul, ← map_pow, ← map_add, ← map_sub]
      congr 1; norm_num
    dsimp only [uP, uM, wP, wM, idx3]
    linear_combination hIn +
      (HahnSeries.C ((3 : κ)⁻¹) * M0.qM 3) * hsP +
      (HahnSeries.C ((3 : κ)⁻¹) * M0.qP 3) * hsM +
      (M0.qP 3 * M0.qM 3) * hc_prod
  -- Order `≥ 2` on `uP i` and `uM i`:
  have hZL0_eq : M0.ZL 0 = (M0.qP 1 - M0.qP 0) * (M0.qM 1 - M0.qM 0) := M0.ZL_eq_qP_sub_mul_qM_sub 0
  have hZL1_eq : M0.ZL 1 = (M0.qP 2 - M0.qP 0) * (M0.qM 2 - M0.qM 0) := M0.ZL_eq_qP_sub_mul_qM_sub 1
  have hZL3_eq : M0.ZL 3 = (M0.qP 2 - M0.qP 1) * (M0.qM 2 - M0.qM 1) := M0.ZL_eq_qP_sub_mul_qM_sub 3
  have hdP10_ne : M0.qP 1 - M0.qP 0 ≠ 0 := fun h0 =>
    M0.ZL_ne_zero 0 (by rw [hZL0_eq, h0, zero_mul])
  have hdM10_ne : M0.qM 1 - M0.qM 0 ≠ 0 := fun h0 =>
    M0.ZL_ne_zero 0 (by rw [hZL0_eq, h0, mul_zero])
  have hdP20_ne : M0.qP 2 - M0.qP 0 ≠ 0 := fun h0 =>
    M0.ZL_ne_zero 1 (by rw [hZL1_eq, h0, zero_mul])
  have hdM20_ne : M0.qM 2 - M0.qM 0 ≠ 0 := fun h0 =>
    M0.ZL_ne_zero 1 (by rw [hZL1_eq, h0, mul_zero])
  have hdP10_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qP 1 - M0.qP 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdP10_ne, hqP0]
  have hdP20_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qP 2 - M0.qP 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdP20_ne, hqP1]
  have hdM10_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qM 1 - M0.qM 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdM10_ne, hqM0]
  have hdM20_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qM 2 - M0.qM 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdM20_ne, hqM1]
  have huP_ge2 : ∀ i : Fin 3, ((2 : ℤ) : WithTop ℤ) ≤ (uP i).orderTop := by
    have hu0 : uP 0 = -(HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) *
        ((M0.qP 1 - M0.qP 0) + (M0.qP 2 - M0.qP 0)) := by
      rw [← (show uP 1 - uP 0 = M0.qP 1 - M0.qP 0 from huP_diff 0 1), ← (show uP 2 - uP 0 = M0.qP 2 - M0.qP 0 from huP_diff 0 2)]
      linear_combination (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * hsum_uP - uP 0 * hc3_L
    have h0 : ((2 : ℤ) : WithTop ℤ) ≤ (uP 0).orderTop := by
      rw [hu0, orderTop_neg_mul_eq, show (2 : ℤ) = 0 + 2 by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_add_ge hdP10_ge2 hdP20_ge2)
    intro i; fin_cases i
    · exact h0
    · have h1 : uP 1 = uP 0 + (M0.qP 1 - M0.qP 0) := by
        have hd : uP 1 - uP 0 = M0.qP 1 - M0.qP 0 := huP_diff 0 1
        linear_combination hd
      change ((2 : ℤ) : WithTop ℤ) ≤ (uP 1).orderTop
      rw [h1]; exact orderTop_add_ge h0 hdP10_ge2
    · have h2 : uP 2 = uP 0 + (M0.qP 2 - M0.qP 0) := by
        have hd : uP 2 - uP 0 = M0.qP 2 - M0.qP 0 := huP_diff 0 2
        linear_combination hd
      change ((2 : ℤ) : WithTop ℤ) ≤ (uP 2).orderTop
      rw [h2]; exact orderTop_add_ge h0 hdP20_ge2
  have huM_ge2 : ∀ i : Fin 3, ((2 : ℤ) : WithTop ℤ) ≤ (uM i).orderTop := by
    have hu0 : uM 0 = -(HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) *
        ((M0.qM 1 - M0.qM 0) + (M0.qM 2 - M0.qM 0)) := by
      rw [← (show uM 1 - uM 0 = M0.qM 1 - M0.qM 0 from huM_diff 0 1), ← (show uM 2 - uM 0 = M0.qM 2 - M0.qM 0 from huM_diff 0 2)]
      linear_combination (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * hsum_uM - uM 0 * hc3_L
    have h0 : ((2 : ℤ) : WithTop ℤ) ≤ (uM 0).orderTop := by
      rw [hu0, orderTop_neg_mul_eq, show (2 : ℤ) = 0 + 2 by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_add_ge hdM10_ge2 hdM20_ge2)
    intro i; fin_cases i
    · exact h0
    · have h1 : uM 1 = uM 0 + (M0.qM 1 - M0.qM 0) := by
        have hd : uM 1 - uM 0 = M0.qM 1 - M0.qM 0 := huM_diff 0 1
        linear_combination hd
      change ((2 : ℤ) : WithTop ℤ) ≤ (uM 1).orderTop
      rw [h1]; exact orderTop_add_ge h0 hdM10_ge2
    · have h2 : uM 2 = uM 0 + (M0.qM 2 - M0.qM 0) := by
        have hd : uM 2 - uM 0 = M0.qM 2 - M0.qM 0 := huM_diff 0 2
        linear_combination hd
      change ((2 : ℤ) : WithTop ℤ) ≤ (uM 2).orderTop
      rw [h2]; exact orderTop_add_ge h0 hdM20_ge2
  have huP_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (uP i).orderTop := fun i =>
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)).trans (huP_ge2 i)
  have huM_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (uM i).orderTop := fun i =>
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)).trans (huM_ge2 i)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop := by
    dsimp only [wP]; rw [show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _) (M0.qP_orderTop_nonneg 3)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop := by
    dsimp only [wM]; rw [show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _) (M0.qM_orderTop_nonneg 3)
  -- Vanishing of `wP.coeff 1, wP.coeff 2, wM.coeff 1, wM.coeff 2` via `Dt^2 (q 3)`:
  obtain ⟨⟨hNP0, hNP1, hNP2, hNP3⟩, ⟨hNM0, hNM1, hNM2, hNM3⟩⟩ := M0.tt_newton_unpack
  have hr_ext_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (M0.r (extEdge3 i)).orderTop := by
    intro i
    have hd_i : (M0.d (extEdge3 i)).order = 0 := by
      fin_cases i <;> [exact hd2; exact hd4; exact hd5]
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M0.r_ne_zero _),
        (M0.order_r_and_coeff _).1, hd_i, neg_zero]
  have hr_ext3_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ ((M0.r (extEdge3 i)) ^ 3).orderTop := by
    intro i
    have h1 := hr_ext_nn i
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M0.r (extEdge3 i)) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
    rw [show (M0.r (extEdge3 i)) ^ 3 = (M0.r (extEdge3 i)) ^ 2 * M0.r (extEdge3 i) by ring,
        show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge h2 h1
  have hDt2_qP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M0.Dt (M0.Dt (M0.qP 3))).orderTop := by
    rw [hNP3]
    have ht : ∀ i : Fin 3,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M0.r (extEdge3 i)) ^ 3 * (M0.qP 3 - M0.qP (idx3 i))).orderTop :=
      fun i => by
        rw [show (0 : ℤ) = 0 + 0 by omega]
        exact orderTop_mul_ge (hr_ext3_nn i)
          (orderTop_sub_ge (M0.qP_orderTop_nonneg 3) (M0.qP_orderTop_nonneg _))
    have hneg0 : (-(M0.r 2) ^ 3 * (M0.qP 3 - M0.qP 0)) = -((M0.r 2) ^ 3 * (M0.qP 3 - M0.qP 0)) := by
      ring
    rw [hneg0]
    exact orderTop_sub_ge (orderTop_sub_ge (by rw [orderTop_neg_eq]; exact ht 0) (ht 1)) (ht 2)
  have hDt2_qM3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M0.Dt (M0.Dt (M0.qM 3))).orderTop := by
    rw [hNM3]
    have ht : ∀ i : Fin 3,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M0.r (extEdge3 i)) ^ 3 * (M0.qM 3 - M0.qM (idx3 i))).orderTop :=
      fun i => by
        rw [show (0 : ℤ) = 0 + 0 by omega]
        exact orderTop_mul_ge (hr_ext3_nn i)
          (orderTop_sub_ge (M0.qM_orderTop_nonneg 3) (M0.qM_orderTop_nonneg _))
    have hneg0 : (-(M0.r 2) ^ 3 * (M0.qM 3 - M0.qM 0)) = -((M0.r 2) ^ 3 * (M0.qM 3 - M0.qM 0)) := by
      ring
    rw [hneg0]
    exact orderTop_sub_ge (orderTop_sub_ge (by rw [orderTop_neg_eq]; exact ht 0) (ht 1)) (ht 2)
  have hwP_c12 : wP.coeff 1 = 0 ∧ wP.coeff 2 = 0 := by
    have hc1 := hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt2_qP3_nn
      (j := 1) (by omega) (by omega) (by omega)
    have hc2 := hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt2_qP3_nn
      (j := 2) (by omega) (by omega) (by omega)
    dsimp only [wP]
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hc1, hc2, mul_zero, and_self]
  have hwM_c12 : wM.coeff 1 = 0 ∧ wM.coeff 2 = 0 := by
    have hc1 := hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt2_qM3_nn
      (j := 1) (by omega) (by omega) (by omega)
    have hc2 := hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt2_qM3_nn
      (j := 2) (by omega) (by omega) (by omega)
    dsimp only [wM]
    simp only [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hc1, hc2, mul_zero, and_self]
  -- 3. Order-2 circular gauge `b1` and Cartesian coordinates `(ux, uy, wx, wy)`:
  let a1 : κ := α_L * c_z ^ 2 * (uP 1 - uP 0).coeff 2
  let b1 : κ := α_L * c_z ^ 2 * (uM 1 - uM 0).coeff 2
  let a2 : κ := α_L * c_z ^ 2 * (uP 2 - uP 0).coeff 2
  let b2 : κ := α_L * c_z ^ 2 * (uM 2 - uM 0).coeff 2
  have ha1b1 : a1 * b1 = 1 := by
    have hZ4 := (M0.order_ZL_and_coeff 0).2
    rw [hd0, show (2 * (2 : ℤ) : ℤ) = 4 by omega, show (-(2 : ℤ) : ℤ) = -2 by omega] at hZ4
    have hcm := coeff_mul_at_sum_orderTop hdP10_ge2 hdM10_ge2
    rw [← hZL0_eq, show (2 + 2 : ℤ) = 4 by omega, hZ4] at hcm
    dsimp only [a1, b1]
    rw [huP_diff 0 1, huM_diff 0 1]; dsimp only [idx3]
    calc (α_L * c_z ^ 2 * (M0.qP 1 - M0.qP 0).coeff 2) *
            (α_L * c_z ^ 2 * (M0.qM 1 - M0.qM 0).coeff 2)
        = (α_L * c_z ^ 2) ^ 2 * ((M0.qP 1 - M0.qP 0).coeff 2 * (M0.qM 1 - M0.qM 0).coeff 2) := by
          ring
      _ = r0_lead ^ 2 * (r0_lead⁻¹) ^ 2 := by rw [hαc2, ← hcm]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0_ne, one_pow]
  have hb1_ne : b1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at ha1b1; exact zero_ne_one ha1b1
  have ha2b2 : a2 * b2 = ω := by
    have hZ4 := (M0.order_ZL_and_coeff 1).2
    rw [hd1, show (2 * (2 : ℤ) : ℤ) = 4 by omega, show (-(2 : ℤ) : ℤ) = -2 by omega, hr1_lead] at hZ4
    have hcm := coeff_mul_at_sum_orderTop hdP20_ge2 hdM20_ge2
    rw [← hZL1_eq, show (2 + 2 : ℤ) = 4 by omega, hZ4] at hcm
    dsimp only [a2, b2]
    rw [huP_diff 0 2, huM_diff 0 2]; dsimp only [idx3]
    have hprod : (α_L * c_z ^ 2) ^ 2 * (((ω * r0_lead)⁻¹) ^ 2) = (ω⁻¹) ^ 2 := by
      rw [hαc2, mul_inv, mul_pow]
      calc r0_lead ^ 2 * ((ω⁻¹) ^ 2 * (r0_lead⁻¹) ^ 2)
          = (r0_lead * r0_lead⁻¹) ^ 2 * (ω⁻¹) ^ 2 := by ring
        _ = (ω⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hr0_ne, one_pow, one_mul]
    have hω_inv2 : (ω⁻¹) ^ 2 = ω := by
      have hω_ne : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at hω_cube; exact zero_ne_one hω_cube
      apply mul_left_cancel₀ (pow_ne_zero 2 hω_ne)
      rw [← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, ← pow_succ, hω_cube]
    calc (α_L * c_z ^ 2 * (M0.qP 2 - M0.qP 0).coeff 2) *
            (α_L * c_z ^ 2 * (M0.qM 2 - M0.qM 0).coeff 2)
        = (α_L * c_z ^ 2) ^ 2 * ((M0.qP 2 - M0.qP 0).coeff 2 * (M0.qM 2 - M0.qM 0).coeff 2) := by
          ring
      _ = ω := by rw [← hcm, hprod, hω_inv2]
  have ha21b21 : (a2 - a1) * (b2 - b1) = ω ^ 2 := by
    have hZ4 := (M0.order_ZL_and_coeff 3).2
    rw [hd3, show (2 * (2 : ℤ) : ℤ) = 4 by omega, show (-(2 : ℤ) : ℤ) = -2 by omega, hr3_lead] at hZ4
    have hdP21_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qP 2 - M0.qP 1).orderTop := by
      rw [show M0.qP 2 - M0.qP 1 = (M0.qP 2 - M0.qP 0) - (M0.qP 1 - M0.qP 0) by ring]
      exact orderTop_sub_ge hdP20_ge2 hdP10_ge2
    have hdM21_ge2 : ((2 : ℤ) : WithTop ℤ) ≤ (M0.qM 2 - M0.qM 1).orderTop := by
      rw [show M0.qM 2 - M0.qM 1 = (M0.qM 2 - M0.qM 0) - (M0.qM 1 - M0.qM 0) by ring]
      exact orderTop_sub_ge hdM20_ge2 hdM10_ge2
    have hcm := coeff_mul_at_sum_orderTop hdP21_ge2 hdM21_ge2
    rw [← hZL3_eq, show (2 + 2 : ℤ) = 4 by omega, hZ4] at hcm
    have hsubP : a2 - a1 = α_L * c_z ^ 2 * (M0.qP 2 - M0.qP 1).coeff 2 := by
      dsimp only [a2, a1]; rw [huP_diff 0 2, huP_diff 0 1]; dsimp only [idx3]
      simp only [HahnSeries.coeff_sub]; ring
    have hsubM : b2 - b1 = α_L * c_z ^ 2 * (M0.qM 2 - M0.qM 1).coeff 2 := by
      dsimp only [b2, b1]; rw [huM_diff 0 2, huM_diff 0 1]; dsimp only [idx3]
      simp only [HahnSeries.coeff_sub]; ring
    rw [hsubP, hsubM]
    have hω_ne : ω ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at hω_cube; exact zero_ne_one hω_cube
    have hω_inv4 : ((ω ^ 2)⁻¹) ^ 2 = ω ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 hω_ne))
      rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hω_ne), one_pow]
      symm
      calc (ω ^ 2) ^ 2 * ω ^ 2 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hω_cube, one_pow]
    calc (α_L * c_z ^ 2 * (M0.qP 2 - M0.qP 1).coeff 2) *
            (α_L * c_z ^ 2 * (M0.qM 2 - M0.qM 1).coeff 2)
        = (α_L * c_z ^ 2) ^ 2 * ((M0.qP 2 - M0.qP 1).coeff 2 * (M0.qM 2 - M0.qM 1).coeff 2) := by
          ring
      _ = r0_lead ^ 2 * (((ω ^ 2 * r0_lead)⁻¹) ^ 2) := by rw [hαc2, ← hcm]
      _ = ((ω ^ 2)⁻¹) ^ 2 := by
          rw [mul_inv, mul_pow]
          calc r0_lead ^ 2 * (((ω ^ 2)⁻¹) ^ 2 * (r0_lead⁻¹) ^ 2)
              = (r0_lead * r0_lead⁻¹) ^ 2 * ((ω ^ 2)⁻¹) ^ 2 := by ring
            _ = ((ω ^ 2)⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hr0_ne, one_pow, one_mul]
      _ = ω ^ 2 := hω_inv4
  obtain ⟨hba2,hb1_b2⟩ : b1*a2 = -(ω^2) ∧ b1⁻¹*b2 = -(ω^2) := by
    have hsum : b1*a2 + a1*b2 = -2*ω^2 := by linear_combination -ha21b21 + ha1b1 + ha2b2 + hω
    have hprod : (b1*a2)*(a1*b2)=ω := by linear_combination (a2*b2)*ha1b1 + ha2b2
    have hsq : (b1*a2 + ω^2)^2=0 := by linear_combination (b1*a2)*hsum - hprod + ω*hω_cube
    have hbase : b1*a2 = -(ω^2) := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
    refine ⟨hbase, ?_⟩
    have hb : b1 ≠ 0 := by intro h; simp [h] at ha1b1
    have hswap : b1⁻¹ = a1 := by
      apply mul_right_cancel₀ hb
      rw [inv_mul_cancel₀ hb, ha1b1]
    rw [hswap]
    linear_combination hsum - hbase
  let i_κ : κ := algebraMap ℂ κ Complex.I
  have hi_sq : i_κ ^ 2 = -1 := by
    dsimp only [i_κ]; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  let P_seq : LaurentSeries κ → ℕ → κ := fun fP k => b1 * α_L * c_z ^ k * fP.coeff (k : ℤ)
  let M_seq : LaurentSeries κ → ℕ → κ := fun fM k => b1⁻¹ * α_L * c_z ^ k * fM.coeff (k : ℤ)
  let X_seq : LaurentSeries κ → LaurentSeries κ → ℕ → κ :=
    fun fP fM k => (2 : κ)⁻¹ * (P_seq fP k + M_seq fM k)
  let Y_seq : LaurentSeries κ → LaurentSeries κ → ℕ → κ :=
    fun fP fM k => -(2 : κ)⁻¹ * i_κ * (P_seq fP k - M_seq fM k)
  have hPM_mul : ∀ {fP fM : LaurentSeries κ}
      (_hfP : ((0 : ℤ) : WithTop ℤ) ≤ fP.orderTop)
      (_hfM : ((0 : ℤ) : WithTop ℤ) ≤ fM.orderTop) (d : ℕ),
      finSum (fun m =>
        X_seq fP fM m * X_seq fP fM (d - m) + Y_seq fP fM m * Y_seq fP fM (d - m)) d =
      α_L ^ 2 * scaledSeq c_z (fP * fM) d := by
    intro fP fM hfP hfM d
    rw [circular_cartesian_dot_sum hi_sq (P_seq fP) (M_seq fM) d,
        scaledSeq_mul c_z hfP hfM d, cauchySeq, finSum_eq_sum_range, finSum_eq_sum_range,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [P_seq, M_seq, scaledSeq]
    calc (b1 * α_L * c_z ^ m * fP.coeff (m : ℤ)) *
            (b1⁻¹ * α_L * c_z ^ (d - m) * fM.coeff ((d - m : ℕ) : ℤ))
        = (b1 * b1⁻¹) * (α_L ^ 2 * ((c_z ^ m * fP.coeff (m : ℤ)) *
            (c_z ^ (d - m) * fM.coeff ((d - m : ℕ) : ℤ)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hb1_ne, one_mul]
  let ux : Fin 3 → ℕ → κ := fun i => X_seq (uP i) (uM i)
  let uy : Fin 3 → ℕ → κ := fun i => Y_seq (uP i) (uM i)
  let wx : ℕ → κ := X_seq wP wM
  let wy : ℕ → κ := Y_seq wP wM
  let x : κ := wx 0
  let y : κ := wy 0
  let o : κ := x * wy 3 - y * wx 3
  -- Prove `x^2 + y^2 = 1` and `wx 3 = -o * y`, `wy 3 = o * x`:
  have huPuM_ge4 : ∀ i : Fin 3, ((4 : ℤ) : WithTop ℤ) ≤ (uP i * uM i).orderTop := fun i => by
    rw [show (4 : ℤ) = 2 + 2 by omega]; exact orderTop_mul_ge (huP_ge2 i) (huM_ge2 i)
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    have hd0_in := hPM_mul hwP_nn hwM_nn 0
    dsimp only [finSum, Nat.sub_zero, x, y, wx, wy] at hd0_in ⊢
    rw [sq, sq, hd0_in, hα_L_sq]
    dsimp only [scaledSeq]; rw [pow_zero, one_mul]
    have hc0 := congrArg (fun s : LaurentSeries κ => s.coeff 0) hinertia_u_w
    simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero] at hc0
    have hu0 : ∀ i : Fin 3, (uP i * uM i).coeff 0 = 0 := fun i =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 4)).trans_le (huPuM_ge4 i))
    have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
    rw [hu0 0, hu0 1, hu0 2, h1_c0, zero_add, zero_add, zero_add] at hc0
    exact hc0
  have hwx1 : wx 1 = 0 := by
    dsimp only [wx, X_seq, P_seq, M_seq]; push_cast; rw [hwP_c12.1, hwM_c12.1]; ring
  have hwy1 : wy 1 = 0 := by
    dsimp only [wy, Y_seq, P_seq, M_seq]; push_cast; rw [hwP_c12.1, hwM_c12.1]; ring
  have hwx2 : wx 2 = 0 := by
    dsimp only [wx, X_seq, P_seq, M_seq]; push_cast; rw [hwP_c12.2, hwM_c12.2]; ring
  have hwy2 : wy 2 = 0 := by
    dsimp only [wy, Y_seq, P_seq, M_seq]; push_cast; rw [hwP_c12.2, hwM_c12.2]; ring
  have hw3_orth : x * wx 3 + y * wy 3 = 0 := by
    have hd3_in := hPM_mul hwP_nn hwM_nn 3
    change ((x * wx 3 + y * wy 3 + (wx 1*wx 2 + wy 1*wy 2)) +
      (wx 2*wx 1 + wy 2*wy 1)) + (wx 3*x + wy 3*y) = _ at hd3_in
    simp only [hwx1, hwy1, hwx2, hwy2, zero_mul, zero_add, add_zero] at hd3_in
    have hc3 := congrArg (fun s : LaurentSeries κ => s.coeff 3) hinertia_u_w
    simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero] at hc3
    have hu3 : ∀ i : Fin 3, (uP i * uM i).coeff 3 = 0 := fun i =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (3 : ℤ) < 4)).trans_le (huPuM_ge4 i))
    have h1_c3 : (1 : LaurentSeries κ).coeff 3 = 0 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (by omega)]
    rw [hu3 0, hu3 1, hu3 2, h1_c3, zero_add, zero_add, zero_add] at hc3
    have hwPM3 : (wP * wM).coeff 3 = 0 :=
      (mul_eq_zero.mp hc3).resolve_left (by norm_num)
    dsimp only [scaledSeq] at hd3_in
    change _ = α_L ^ 2 * (c_z ^ 3 * (wP*wM).coeff 3) at hd3_in
    rw [hwPM3, mul_zero, mul_zero] at hd3_in
    linear_combination (2 : κ)⁻¹ * hd3_in
  have hwx3 : wx 3 = -o * y := by
    dsimp only [o]; linear_combination -(wx 3) * hunit + x * hw3_orth
  have hwy3 : wy 3 = o * x := by
    dsimp only [o]; linear_combination -(wy 3) * hunit + y * hw3_orth
  -- Check `ux, uy` at `k = 0, 1, 2` and center-of-mass sums:
  have hux0 : ∀ i : Fin 3, ux i 0 = 0 := fun i => by
    have hp := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)).trans_le (huP_ge2 i))
    have hm := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)).trans_le (huM_ge2 i))
    dsimp only [ux, X_seq, P_seq, M_seq]; push_cast; rw [hp, hm]; ring
  have huy0 : ∀ i : Fin 3, uy i 0 = 0 := fun i => by
    have hp := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)).trans_le (huP_ge2 i))
    have hm := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)).trans_le (huM_ge2 i))
    dsimp only [uy, Y_seq, P_seq, M_seq]; push_cast; rw [hp, hm]; ring
  have hux1 : ∀ i : Fin 3, ux i 1 = 0 := fun i => by
    have hp := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le (huP_ge2 i))
    have hm := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le (huM_ge2 i))
    dsimp only [ux, X_seq, P_seq, M_seq]; push_cast; rw [hp, hm]; ring
  have huy1 : ∀ i : Fin 3, uy i 1 = 0 := fun i => by
    have hp := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le (huP_ge2 i))
    have hm := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le (huM_ge2 i))
    dsimp only [uy, Y_seq, P_seq, M_seq]; push_cast; rw [hp, hm]; ring
  have hsum_P : ∀ k : ℕ, P_seq (uP 0) k + P_seq (uP 1) k + P_seq (uP 2) k = 0 := fun k => by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (k : ℤ)) hsum_uP
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hc
    dsimp only [P_seq]; linear_combination (b1 * α_L * c_z ^ k) * hc
  have hsum_M : ∀ k : ℕ, M_seq (uM 0) k + M_seq (uM 1) k + M_seq (uM 2) k = 0 := fun k => by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (k : ℤ)) hsum_uM
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hc
    dsimp only [M_seq]; linear_combination (b1⁻¹ * α_L * c_z ^ k) * hc
  have hsum_ux : ∀ k : ℕ, ux 0 k + ux 1 k + ux 2 k = 0 := fun k => by
    dsimp only [ux, X_seq]; linear_combination (2 : κ)⁻¹ * (hsum_P k + hsum_M k)
  have hsum_uy : ∀ k : ℕ, uy 0 k + uy 1 k + uy 2 k = 0 := fun k => by
    dsimp only [uy, Y_seq]; linear_combination -(2 : κ)⁻¹ * i_κ * (hsum_P k - hsum_M k)
  have hP10_2 : P_seq (uP 1) 2 - P_seq (uP 0) 2 = 1 := by
    have h : P_seq (uP 1) 2 - P_seq (uP 0) 2 = b1 * a1 := by
      dsimp only [P_seq, a1]; rw [HahnSeries.coeff_sub]; ring
    rw [h, mul_comm, ha1b1]
  have hM10_2 : M_seq (uM 1) 2 - M_seq (uM 0) 2 = 1 := by
    have h : M_seq (uM 1) 2 - M_seq (uM 0) 2 = b1⁻¹ * b1 := by
      dsimp only [M_seq, b1]; rw [HahnSeries.coeff_sub]; ring
    rw [h, inv_mul_cancel₀ hb1_ne]
  have hP20_2 : P_seq (uP 2) 2 - P_seq (uP 0) 2 = -(ω ^ 2) := by
    have h : P_seq (uP 2) 2 - P_seq (uP 0) 2 = b1 * a2 := by
      dsimp only [P_seq, a2]; rw [HahnSeries.coeff_sub]; ring
    rw [h, hba2]
  have hM20_2 : M_seq (uM 2) 2 - M_seq (uM 0) 2 = -(ω ^ 2) := by
    have h : M_seq (uM 2) 2 - M_seq (uM 0) 2 = b1⁻¹ * b2 := by
      dsimp only [M_seq, b2]; rw [HahnSeries.coeff_sub]; ring
    rw [h, hb1_b2]
  have hωm1_inv : (ω - 1) * ((3 : κ)⁻¹ * (ω ^ 2 - 1)) = 1 := by
    linear_combination (3 : κ)⁻¹ * (ω - 2) * hω
  have hωm1_ne : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne_one
  have hP2_vals :
      P_seq (uP 0) 2 = (ω - 1)⁻¹ ∧
      P_seq (uP 1) 2 = ω * (ω - 1)⁻¹ ∧
      P_seq (uP 2) 2 = ω ^ 2 * (ω - 1)⁻¹ := by
    have hp0 : P_seq (uP 0) 2 = (3 : κ)⁻¹ * (ω ^ 2 - 1) := by
      linear_combination (3 : κ)⁻¹ * (hsum_P 2 - hP10_2 - hP20_2)
    have hinv_eq : (ω - 1)⁻¹ = (3 : κ)⁻¹ * (ω ^ 2 - 1) :=
      mul_left_cancel₀ hωm1_ne ((mul_inv_cancel₀ hωm1_ne).trans hωm1_inv.symm)
    refine ⟨hp0.trans hinv_eq.symm, ?_, ?_⟩
    · rw [hinv_eq]
      linear_combination hp0 + hP10_2 - hωm1_inv
    · rw [hinv_eq]
      linear_combination hp0 + hP20_2 - ((ω^2-ω+1)/3)*hω
  have hM2_vals :
      M_seq (uM 0) 2 = (ω - 1)⁻¹ ∧
      M_seq (uM 1) 2 = ω * (ω - 1)⁻¹ ∧
      M_seq (uM 2) 2 = ω ^ 2 * (ω - 1)⁻¹ := by
    have hm0 : M_seq (uM 0) 2 = (3 : κ)⁻¹ * (ω ^ 2 - 1) := by
      linear_combination (3 : κ)⁻¹ * (hsum_M 2 - hM10_2 - hM20_2)
    have hinv_eq : (ω - 1)⁻¹ = (3 : κ)⁻¹ * (ω ^ 2 - 1) :=
      mul_left_cancel₀ hωm1_ne ((mul_inv_cancel₀ hωm1_ne).trans hωm1_inv.symm)
    refine ⟨hm0.trans hinv_eq.symm, ?_, ?_⟩
    · rw [hinv_eq]
      linear_combination hm0 + hM10_2 - hωm1_inv
    · rw [hinv_eq]
      linear_combination hm0 + hM20_2 - ((ω^2-ω+1)/3)*hω
  have hux2_0 : ux 0 2 = (ω - 1)⁻¹ := by
    dsimp only [ux, X_seq]; rw [hP2_vals.1, hM2_vals.1]; ring
  have hux2_1 : ux 1 2 = ω * (ω - 1)⁻¹ := by
    dsimp only [ux, X_seq]; rw [hP2_vals.2.1, hM2_vals.2.1]; ring
  have hux2_2 : ux 2 2 = ω ^ 2 * (ω - 1)⁻¹ := by
    dsimp only [ux, X_seq]; rw [hP2_vals.2.2, hM2_vals.2.2]; ring
  have huy2 : ∀ i : Fin 3, uy i 2 = 0 := fun i => by
    fin_cases i
    · change uy 0 2 = 0
      dsimp only [uy, Y_seq]; rw [hP2_vals.1, hM2_vals.1]; ring
    · change uy 1 2 = 0
      dsimp only [uy, Y_seq]; rw [hP2_vals.2.1, hM2_vals.2.1]; ring
    · change uy 2 2 = 0
      dsimp only [uy, Y_seq]; rw [hP2_vals.2.2, hM2_vals.2.2]; ring
  -- 4. Reciprocal series `rInt, rExt`, signs `ε`, and Cauchy product relations:
  let R_int_L : Fin 3 → LaurentSeries κ := fun e =>
    (HahnSeries.C (r0_lead⁻¹) : LaurentSeries κ) * HahnSeries.single 2 1 * M0.r (intEdge3 e)
  let S_int_L : Fin 3 → LaurentSeries κ := fun e =>
    (HahnSeries.C (α_L ^ 2 * c_z ^ 4) : LaurentSeries κ) * HahnSeries.single (-4) 1 *
      M0.ZL (intEdge3 e)
  let R_ext_L : Fin 3 → LaurentSeries κ := fun i =>
    (HahnSeries.C (α_L⁻¹) : LaurentSeries κ) * M0.r (extEdge3 i)
  let S_ext_L : Fin 3 → LaurentSeries κ := fun i =>
    (HahnSeries.C (α_L ^ 2) : LaurentSeries κ) * M0.ZL (extEdge3 i)
  have hR_int_nn : ∀ e : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (R_int_L e).orderTop := fun e => by
    have hd_e : (M0.d (intEdge3 e)).order = 2 := by
      fin_cases e <;> [exact hd0; exact hd1; exact hd3]
    have hr_ge : ((-2 : ℤ) : WithTop ℤ) ≤ (M0.r (intEdge3 e)).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M0.r_ne_zero _),
          (M0.order_r_and_coeff _).1, hd_e]
    have hs2 : ((2 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (2 : ℤ) (1 : κ)).orderTop := by
      rw [HahnSeries.orderTop_single one_ne_zero]
    dsimp only [R_int_L]
    rw [show (0 : ℤ) = (0 + 2) + (-2) by omega]
    exact orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hs2) hr_ge
  have hS_int_nn : ∀ e : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (S_int_L e).orderTop := fun e => by
    have hd_e : (M0.d (intEdge3 e)).order = 2 := by
      fin_cases e <;> [exact hd0; exact hd1; exact hd3]
    have hZ_ge : ((4 : ℤ) : WithTop ℤ) ≤ (M0.ZL (intEdge3 e)).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M0.ZL_ne_zero _),
          (M0.order_ZL_and_coeff _).1, hd_e]; rfl
    have hsm4 : ((-4 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-4 : ℤ) (1 : κ)).orderTop := by
      rw [HahnSeries.orderTop_single one_ne_zero]
    dsimp only [S_int_L]
    rw [show (0 : ℤ) = (0 + (-4)) + 4 by omega]
    exact orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hsm4) hZ_ge
  have hSR_int_one : ∀ e : Fin 3, S_int_L e * (R_int_L e) ^ 2 = 1 := fun e => by
    have hconst : (HahnSeries.C (α_L ^ 2 * c_z ^ 4) : LaurentSeries κ) *
        (HahnSeries.C (r0_lead⁻¹)) ^ 2 = 1 := by
      rw [← map_pow, ← map_mul]
      have hc : (α_L ^ 2 * c_z ^ 4) * (r0_lead⁻¹) ^ 2 = 1 := by
        calc (α_L ^ 2 * c_z ^ 4) * (r0_lead⁻¹) ^ 2
            = (α_L * c_z ^ 2) ^ 2 * (r0_lead⁻¹) ^ 2 := by ring
          _ = 1 := by rw [hαc2, ← mul_pow, mul_inv_cancel₀ hr0_ne, one_pow]
      rw [hc, map_one]
    have hsing : (HahnSeries.single (-4 : ℤ) (1 : κ)) * (HahnSeries.single (2 : ℤ) (1 : κ)) ^ 2 = 1 := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one]
      change HahnSeries.single (0 : ℤ) (1 : κ) = 1
      exact HahnSeries.single_zero_one
    dsimp only [S_int_L, R_int_L]
    calc ((HahnSeries.C (α_L ^ 2 * c_z ^ 4) : LaurentSeries κ) * HahnSeries.single (-4) 1 *
            M0.ZL (intEdge3 e)) *
          ((HahnSeries.C (r0_lead⁻¹) : LaurentSeries κ) * HahnSeries.single 2 1 *
            M0.r (intEdge3 e)) ^ 2
        = ((HahnSeries.C (α_L ^ 2 * c_z ^ 4) : LaurentSeries κ) * (HahnSeries.C (r0_lead⁻¹)) ^ 2) *
          (HahnSeries.single (-4) 1 * (HahnSeries.single 2 1) ^ 2) *
          (M0.ZL (intEdge3 e) * (M0.r (intEdge3 e)) ^ 2) := by ring
      _ = 1 := by rw [hconst, hsing, one_mul, one_mul]; exact M0.hZr_inv (intEdge3 e)
  have hR_ext_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (R_ext_L i).orderTop := fun i => by
    dsimp only [R_ext_L]; rw [show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _) (hr_ext_nn i)
  have hS_ext_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (S_ext_L i).orderTop := fun i => by
    dsimp only [S_ext_L]; rw [show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _)
      ((zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨M0.Z_PS _, rfl⟩)
  have hSR_ext_one : ∀ i : Fin 3, S_ext_L i * (R_ext_L i) ^ 2 = 1 := fun i => by
    have hc : (HahnSeries.C (α_L ^ 2) : LaurentSeries κ) * (HahnSeries.C (α_L⁻¹)) ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hα_L_ne, one_pow, map_one]
    dsimp only [S_ext_L, R_ext_L]
    calc ((HahnSeries.C (α_L ^ 2) : LaurentSeries κ) * M0.ZL (extEdge3 i)) *
            ((HahnSeries.C (α_L⁻¹) : LaurentSeries κ) * M0.r (extEdge3 i)) ^ 2
        = ((HahnSeries.C (α_L ^ 2) : LaurentSeries κ) * (HahnSeries.C (α_L⁻¹)) ^ 2) *
            (M0.ZL (extEdge3 i) * (M0.r (extEdge3 i)) ^ 2) := by ring
      _ = 1 := by rw [hc, one_mul]; exact M0.hZr_inv (extEdge3 i)
  let rInt : Fin 3 → ℕ → κ := fun e => scaledSeq c_z (R_int_L e)
  let rExt : Fin 3 → ℕ → κ := fun i => scaledSeq c_z (R_ext_L i)
  let ε : Fin 3 → κ := fun i => rExt i 0
  have hrInt0_0 : rInt 0 0 = 1 := by
    dsimp only [rInt, scaledSeq, R_int_L, intEdge3]
    rw [pow_zero, one_mul, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_single_mul, one_mul, Nat.cast_zero, show (0 - 2 : ℤ) = -2 by omega]
    exact inv_mul_cancel₀ hr0_ne
  have hrInt0_1 : rInt 1 0 = ω := by
    dsimp only [rInt, scaledSeq, R_int_L, intEdge3]
    rw [pow_zero, one_mul, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_single_mul, one_mul, Nat.cast_zero, show (0 - 2 : ℤ) = -2 by omega, hr1_lead,
        mul_comm ω, inv_mul_cancel_left₀ hr0_ne]
  have hrInt0_2 : rInt 2 0 = ω ^ 2 := by
    dsimp only [rInt, scaledSeq, R_int_L, intEdge3]
    rw [pow_zero, one_mul, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_single_mul, one_mul, Nat.cast_zero, show (0 - 2 : ℤ) = -2 by omega, hr3_lead,
        mul_comm (ω ^ 2), inv_mul_cancel_left₀ hr0_ne]
  have hsExt_eq : ∀ (i : Fin 3) (d : ℕ),
      finSum (fun n =>
        (wx n - ux i n) * (wx (d - n) - ux i (d - n)) +
        (wy n - uy i n) * (wy (d - n) - uy i (d - n))) d =
      scaledSeq c_z (S_ext_L i) d := by
    intro i d
    have hX_sub : ∀ k : ℕ, wx k - ux i k = X_seq (wP - uP i) (wM - uM i) k := fun k => by
      dsimp only [wx, ux, X_seq, P_seq, M_seq]; simp only [HahnSeries.coeff_sub]; ring
    have hY_sub : ∀ k : ℕ, wy k - uy i k = Y_seq (wP - uP i) (wM - uM i) k := fun k => by
      dsimp only [wy, uy, Y_seq, P_seq, M_seq]; simp only [HahnSeries.coeff_sub]; ring
    simp_rw [hX_sub, hY_sub]
    rw [hPM_mul (orderTop_sub_ge hwP_nn (huP_nn i)) (orderTop_sub_ge hwM_nn (huM_nn i)) d]
    have hZ_i : (wP - uP i) * (wM - uM i) = M0.ZL (extEdge3 i) := by
      rw [hwP_diff i, hwM_diff i]
      fin_cases i <;>
        [exact (M0.ZL_eq_qP_sub_mul_qM_sub 2).symm;
         exact (M0.ZL_eq_qP_sub_mul_qM_sub 4).symm;
         exact (M0.ZL_eq_qP_sub_mul_qM_sub 5).symm]
    rw [hZ_i]
    dsimp only [scaledSeq, S_ext_L]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]; ring
  have hε : ∀ i : Fin 3, ε i = 1 ∨ ε i = -1 := fun i => by
    have h1 := congrArg (fun f => scaledSeq c_z f 0) (hSR_ext_one i)
    have hR2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_ext_L i) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hR_ext_nn i) (hR_ext_nn i)
    rw [scaledSeq_mul c_z (hS_ext_nn i) hR2_nn 0,
        show (R_ext_L i) ^ 2 = R_ext_L i * R_ext_L i from sq _,
        cauchySeq, finSum, Nat.sub_zero,
        scaledSeq_mul c_z (hR_ext_nn i) (hR_ext_nn i) 0,
        cauchySeq, finSum, Nat.sub_zero, ← hsExt_eq i 0] at h1
    dsimp only [finSum, Nat.sub_zero] at h1
    rw [hux0 i, huy0 i, sub_zero, sub_zero] at h1
    change (x * x + y * y) * (ε i * ε i) = scaledSeq c_z 1 0 at h1
    have hs1 : scaledSeq c_z (1 : LaurentSeries κ) 0 = 1 := by
      dsimp only [scaledSeq]
      rw [pow_zero, one_mul, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, Nat.cast_zero, HahnSeries.coeff_single_same]
    rw [← sq, ← sq, hunit, one_mul, hs1] at h1
    exact sq_eq_one_iff.mp (by simpa [sq] using h1)
  have hrExt_rel : ∀ (i : Fin 3) (d : ℕ), 1 ≤ d →
      let s := fun m => finSum (fun n =>
        (wx n - ux i n) * (wx (m - n) - ux i (m - n)) +
        (wy n - uy i n) * (wy (m - n) - uy i (m - n))) m
      cauchySeq s (cauchySeq (rExt i) (rExt i)) d = 0 := by
    intro i d hd
    dsimp only
    have hfun_s : (fun m => finSum (fun n =>
        (wx n - ux i n) * (wx (m - n) - ux i (m - n)) +
        (wy n - uy i n) * (wy (m - n) - uy i (m - n))) m) = scaledSeq c_z (S_ext_L i) :=
      funext (hsExt_eq i)
    have hfun_r2 : cauchySeq (rExt i) (rExt i) = scaledSeq c_z ((R_ext_L i) ^ 2) := by
      funext m; rw [sq]; exact (scaledSeq_mul c_z (hR_ext_nn i) (hR_ext_nn i) m).symm
    have hR2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_ext_L i) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hR_ext_nn i) (hR_ext_nn i)
    rw [hfun_s, hfun_r2, ← scaledSeq_mul c_z (hS_ext_nn i) hR2_nn d, hSR_ext_one i]
    dsimp only [scaledSeq]
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne (by omega), mul_zero]
  have hsInt_eq : ∀ (e : Fin 3) (d : ℕ),
      let i : Fin 3 := match e with | 0 => 0 | 1 => 0 | 2 => 1
      let j : Fin 3 := match e with | 0 => 1 | 1 => 2 | 2 => 2
      finSum (fun n =>
        (ux j (n + 2) - ux i (n + 2)) * (ux j (d - n + 2) - ux i (d - n + 2)) +
        (uy j (n + 2) - uy i (n + 2)) * (uy j (d - n + 2) - uy i (d - n + 2))) d =
      scaledSeq c_z (S_int_L e) d := by
    intro e d i j
    let ΔP : LaurentSeries κ := HahnSeries.single (-2) 1 * (uP j - uP i)
    let ΔM : LaurentSeries κ := HahnSeries.single (-2) 1 * (uM j - uM i)
    have hΔP_nn : ((0 : ℤ) : WithTop ℤ) ≤ ΔP.orderTop := by
      dsimp only [ΔP]; rw [show (0 : ℤ) = (-2) + 2 by omega]
      exact orderTop_mul_ge (by rw [HahnSeries.orderTop_single one_ne_zero])
        (orderTop_sub_ge (huP_ge2 j) (huP_ge2 i))
    have hΔM_nn : ((0 : ℤ) : WithTop ℤ) ≤ ΔM.orderTop := by
      dsimp only [ΔM]; rw [show (0 : ℤ) = (-2) + 2 by omega]
      exact orderTop_mul_ge (by rw [HahnSeries.orderTop_single one_ne_zero])
        (orderTop_sub_ge (huM_ge2 j) (huM_ge2 i))
    have hX_sh : ∀ m : ℕ, ux j (m + 2) - ux i (m + 2) = c_z ^ 2 * X_seq ΔP ΔM m := fun m => by
      dsimp only [ux, X_seq, P_seq, M_seq, ΔP, ΔM]
      rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
          show ((m : ℤ) - (-2) : ℤ) = ((m + 2 : ℕ) : ℤ) by omega,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub]
      rw [pow_add c_z m 2]; ring
    have hY_sh : ∀ m : ℕ, uy j (m + 2) - uy i (m + 2) = c_z ^ 2 * Y_seq ΔP ΔM m := fun m => by
      dsimp only [uy, Y_seq, P_seq, M_seq, ΔP, ΔM]
      rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
          show ((m : ℤ) - (-2) : ℤ) = ((m + 2 : ℕ) : ℤ) by omega,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub]
      rw [pow_add c_z m 2]; ring
    simp_rw [hX_sh, hY_sh]
    have hpull : finSum (fun n =>
        (c_z ^ 2 * X_seq ΔP ΔM n) * (c_z ^ 2 * X_seq ΔP ΔM (d - n)) +
        (c_z ^ 2 * Y_seq ΔP ΔM n) * (c_z ^ 2 * Y_seq ΔP ΔM (d - n))) d =
      c_z ^ 4 * finSum (fun n =>
        X_seq ΔP ΔM n * X_seq ΔP ΔM (d - n) + Y_seq ΔP ΔM n * Y_seq ΔP ΔM (d - n)) d := by
      rw [finSum_eq_sum_range, finSum_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hpull, hPM_mul hΔP_nn hΔM_nn d]
    have hΔ_prod : ΔP * ΔM = HahnSeries.single (-4) 1 * M0.ZL (intEdge3 e) := by
      dsimp only [ΔP, ΔM]
      have hs4 : (HahnSeries.single (-2 : ℤ) (1 : κ)) * HahnSeries.single (-2 : ℤ) (1 : κ) =
          HahnSeries.single (-4 : ℤ) (1 : κ) := by
        rw [HahnSeries.single_mul_single, mul_one]; rfl
      have hZ_e : (uP j - uP i) * (uM j - uM i) = M0.ZL (intEdge3 e) := by
        rw [huP_diff i j, huM_diff i j]
        fin_cases e <;>
          [exact (M0.ZL_eq_qP_sub_mul_qM_sub 0).symm;
           exact (M0.ZL_eq_qP_sub_mul_qM_sub 1).symm;
           exact (M0.ZL_eq_qP_sub_mul_qM_sub 3).symm]
      calc (HahnSeries.single (-2) 1 * (uP j - uP i)) *
              (HahnSeries.single (-2) 1 * (uM j - uM i))
          = (HahnSeries.single (-2) 1 * HahnSeries.single (-2) 1) *
              ((uP j - uP i) * (uM j - uM i)) := by ring
        _ = _ := by rw [hs4, hZ_e]
    rw [hΔ_prod]
    dsimp only [scaledSeq, S_int_L]
    rw [mul_assoc]; simp only [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_mul, one_mul]; ring
  have hrInt_rel : ∀ (e : Fin 3) (d : ℕ), 1 ≤ d →
      let i : Fin 3 := match e with | 0 => 0 | 1 => 0 | 2 => 1
      let j : Fin 3 := match e with | 0 => 1 | 1 => 2 | 2 => 2
      let s := fun m => finSum (fun n =>
        (ux j (n + 2) - ux i (n + 2)) * (ux j (m - n + 2) - ux i (m - n + 2)) +
        (uy j (n + 2) - uy i (n + 2)) * (uy j (m - n + 2) - uy i (m - n + 2))) m
      cauchySeq s (cauchySeq (rInt e) (rInt e)) d = 0 := by
    intro e d hd
    dsimp only
    have hfun_s : (fun m => finSum (fun n =>
        (ux (match e with | 0 => 1 | 1 => 2 | 2 => 2) (n + 2) -
          ux (match e with | 0 => 0 | 1 => 0 | 2 => 1) (n + 2)) *
        (ux (match e with | 0 => 1 | 1 => 2 | 2 => 2) (m - n + 2) -
          ux (match e with | 0 => 0 | 1 => 0 | 2 => 1) (m - n + 2)) +
        (uy (match e with | 0 => 1 | 1 => 2 | 2 => 2) (n + 2) -
          uy (match e with | 0 => 0 | 1 => 0 | 2 => 1) (n + 2)) *
        (uy (match e with | 0 => 1 | 1 => 2 | 2 => 2) (m - n + 2) -
          uy (match e with | 0 => 0 | 1 => 0 | 2 => 1) (m - n + 2))) m) =
        scaledSeq c_z (S_int_L e) := funext (hsInt_eq e)
    have hfun_r2 : cauchySeq (rInt e) (rInt e) = scaledSeq c_z ((R_int_L e) ^ 2) := by
      funext m; rw [sq]; exact (scaledSeq_mul c_z (hR_int_nn e) (hR_int_nn e) m).symm
    have hR2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_int_L e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hR_int_nn e) (hR_int_nn e)
    rw [hfun_s, hfun_r2, ← scaledSeq_mul c_z (hS_int_nn e) hR2_nn d, hSR_int_one e]
    dsimp only [scaledSeq]
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne (by omega), mul_zero]
  -- 5. Force & acceleration extraction helpers for `k ≥ 3`:
  have hDt2_scale : ∀ (g : κ) (f : LaurentSeries κ) (k : ℕ),
      g * α_L * c_z ^ k * (M0.Dt (M0.Dt f)).coeff ((k : ℤ) - 6) =
        ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * (g * α_L * c_z ^ k * f.coeff (k : ℤ)) := by
    intro g f k
    rw [hnorm.coeff_Dt_sq f ((k : ℤ) - 6), hmt,
        show ((k : ℤ) - 6 + 2 * (3 : ℤ) : ℤ) = (k : ℤ) by omega,
        show ((k : ℤ) - 6 + (3 : ℤ) : ℤ) = (k : ℤ) - 3 by omega]
    push_cast; norm_num; ring
  let cInt_seq : Fin 3 → ℕ → κ := fun e => cauchySeq (cauchySeq (rInt e) (rInt e)) (rInt e)
  let cExt_seq : Fin 3 → ℕ → κ := fun i => cauchySeq (cauchySeq (rExt i) (rExt i)) (rExt i)
  have hcInt_eq : ∀ (e : Fin 3) (m : ℕ), cInt_seq e m = scaledSeq c_z ((R_int_L e) ^ 3) m := by
    intro e m
    have hR2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_int_L e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hR_int_nn e) (hR_int_nn e)
    have hfun2 : cauchySeq (rInt e) (rInt e) = scaledSeq c_z ((R_int_L e) ^ 2) := by
      funext n; rw [sq]; exact (scaledSeq_mul c_z (hR_int_nn e) (hR_int_nn e) n).symm
    dsimp only [cInt_seq]
    rw [hfun2, ← scaledSeq_mul c_z hR2_nn (hR_int_nn e) m,
        show (R_int_L e) ^ 2 * R_int_L e = (R_int_L e) ^ 3 by ring]
  have hcExt_eq : ∀ (i : Fin 3) (m : ℕ), cExt_seq i m = scaledSeq c_z ((R_ext_L i) ^ 3) m := by
    intro i m
    have hR2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_ext_L i) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hR_ext_nn i) (hR_ext_nn i)
    have hfun2 : cauchySeq (rExt i) (rExt i) = scaledSeq c_z ((R_ext_L i) ^ 2) := by
      funext n; rw [sq]; exact (scaledSeq_mul c_z (hR_ext_nn i) (hR_ext_nn i) n).symm
    dsimp only [cExt_seq]
    rw [hfun2, ← scaledSeq_mul c_z hR2_nn (hR_ext_nn i) m,
        show (R_ext_L i) ^ 2 * R_ext_L i = (R_ext_L i) ^ 3 by ring]
  have hint_force_coeff : ∀ (g : κ) (uS : Fin 3 → LaurentSeries κ)
      (huS_ge2 : ∀ i : Fin 3, ((2 : ℤ) : WithTop ℤ) ≤ (uS i).orderTop)
      (e i0 j0 : Fin 3) (k : ℕ), 2 ≤ k →
      g * α_L * c_z ^ k *
        ((M0.r (intEdge3 e)) ^ 3 * (uS j0 - uS i0)).coeff ((k : ℤ) - 6) =
      (2 : κ) * (27 : κ)⁻¹ *
        cauchySeq (fun m => g * α_L * c_z ^ (m + 2) * (uS j0 - uS i0).coeff ((m + 2 : ℕ) : ℤ))
          (cInt_seq e) (k - 2) := by
    intro g uS huS_ge2 e i0 j0 k hk
    have hr_rel : M0.r (intEdge3 e) =
        (HahnSeries.C r0_lead : LaurentSeries κ) * HahnSeries.single (-2) 1 * R_int_L e := by
      dsimp only [R_int_L]
      have hc : (HahnSeries.C r0_lead : LaurentSeries κ) * HahnSeries.C (r0_lead⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hr0_ne, map_one]
      have hs : (HahnSeries.single (-2 : ℤ) (1 : κ)) * HahnSeries.single (2 : ℤ) (1 : κ) = 1 := by
        rw [HahnSeries.single_mul_single, mul_one]; exact HahnSeries.single_zero_one
      calc M0.r (intEdge3 e)
          = ((HahnSeries.C r0_lead : LaurentSeries κ) * HahnSeries.C (r0_lead⁻¹)) *
              (HahnSeries.single (-2) 1 * HahnSeries.single 2 1) * M0.r (intEdge3 e) := by
            rw [hc, hs, one_mul, one_mul]
        _ = _ := by ring
    let ΔS : LaurentSeries κ := HahnSeries.single (-2) 1 * (uS j0 - uS i0)
    have hΔS_nn : ((0 : ℤ) : WithTop ℤ) ≤ ΔS.orderTop := by
      dsimp only [ΔS]; rw [show (0 : ℤ) = (-2) + 2 by omega]
      exact orderTop_mul_ge (by rw [HahnSeries.orderTop_single one_ne_zero])
        (orderTop_sub_ge (huS_ge2 j0) (huS_ge2 i0))
    have hR3_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_int_L e) ^ 3).orderTop := by
      have h1 := hR_int_nn e
      have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((R_int_L e) ^ 2).orderTop := by
        rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
      rw [show (R_int_L e) ^ 3 = (R_int_L e) ^ 2 * R_int_L e by ring, show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge h2 h1
    have hprod_eq : (M0.r (intEdge3 e)) ^ 3 * (uS j0 - uS i0) =
        (HahnSeries.C ((2 : κ) * (27 : κ)⁻¹) : LaurentSeries κ) *
          (HahnSeries.single (-4) 1 * (ΔS * (R_int_L e) ^ 3)) := by
      rw [hr_rel]
      dsimp only [ΔS]
      have hs : ((HahnSeries.single (-2 : ℤ) (1 : κ)) ^ 3) =
          HahnSeries.single (-4 : ℤ) (1 : κ) * HahnSeries.single (-2 : ℤ) (1 : κ) := by
        rw [show (-2 : ℤ) = -2 from rfl, pow_succ, sq, HahnSeries.single_mul_single,
            HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one]; rfl
      have hc3 : (HahnSeries.C r0_lead : LaurentSeries κ) ^ 3 =
          HahnSeries.C ((2 : κ) * (27 : κ)⁻¹) := by
        rw [← map_pow, hr0_cube]
      calc ((HahnSeries.C r0_lead : LaurentSeries κ) * HahnSeries.single (-2) 1 * R_int_L e) ^ 3 *
              (uS j0 - uS i0)
          = (HahnSeries.C r0_lead : LaurentSeries κ) ^ 3 *
              ((HahnSeries.single (-2) 1) ^ 3 * ((uS j0 - uS i0) * (R_int_L e) ^ 3)) := by ring
        _ = _ := by rw [hc3, hs]; ring
    rw [hprod_eq, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_single_mul, one_mul,
        show ((k : ℤ) - 6 - (-4) : ℤ) = ((k - 2 : ℕ) : ℤ) by omega]
    have hpow_k : c_z ^ k = c_z ^ 2 * c_z ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    have hsc := scaledSeq_mul c_z hΔS_nn hR3_nn (k - 2)
    dsimp only [scaledSeq] at hsc
    calc g * α_L * c_z ^ k *
            ((2 : κ) * (27 : κ)⁻¹ * (ΔS * (R_int_L e) ^ 3).coeff ((k - 2 : ℕ) : ℤ))
        = (2 : κ) * (27 : κ)⁻¹ *
            ((g * α_L * c_z ^ 2) *
              (c_z ^ (k - 2) * (ΔS * (R_int_L e) ^ 3).coeff ((k - 2 : ℕ) : ℤ))) := by
          rw [hpow_k]; ring
      _ = _ := by
          rw [hsc, cauchySeq, cauchySeq, finSum_eq_sum_range, finSum_eq_sum_range, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hcInt_eq]
          dsimp only [scaledSeq, ΔS]
          rw [HahnSeries.coeff_single_mul, one_mul,
              show ((m : ℤ) - (-2) : ℤ) = ((m + 2 : ℕ) : ℤ) by omega, pow_add c_z m 2]
          ring
  have hext_force_coeff : ∀ (g : κ) (wS : LaurentSeries κ) (uS : Fin 3 → LaurentSeries κ)
      (hwS_nn : ((0 : ℤ) : WithTop ℤ) ≤ wS.orderTop)
      (huS_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (uS i).orderTop)
      (i0 : Fin 3) (k : ℕ),
      g * α_L * c_z ^ k *
        ((M0.r (extEdge3 i0)) ^ 3 * (wS - uS i0)).coeff ((k : ℤ) - 6) =
      (2 : κ) * (27 : κ)⁻¹ *
        (if k < 6 then 0 else
          cauchySeq (fun m => g * α_L * c_z ^ m * (wS - uS i0).coeff (m : ℤ))
            (cExt_seq i0) (k - 6)) := by
    intro g wS uS hwS_nn huS_nn i0 k
    by_cases hk6 : k < 6
    · simp only [hk6, ↓reduceIte, mul_zero]
      have hnn : ((0 : ℤ) : WithTop ℤ) ≤ ((M0.r (extEdge3 i0)) ^ 3 * (wS - uS i0)).orderTop := by
        rw [show (0 : ℤ) = 0 + 0 by omega]
        exact orderTop_mul_ge (hr_ext3_nn i0) (orderTop_sub_ge hwS_nn (huS_nn i0))
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (k : ℤ) - 6 < 0)).trans_le hnn), mul_zero]
    · simp only [hk6, ↓reduceIte]
      have hr_rel : M0.r (extEdge3 i0) =
          (HahnSeries.C α_L : LaurentSeries κ) * R_ext_L i0 := by
        dsimp only [R_ext_L]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα_L_ne, map_one, one_mul]
      have hR3_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R_ext_L i0) ^ 3).orderTop := by
        have h1 := hR_ext_nn i0
        have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((R_ext_L i0) ^ 2).orderTop := by
          rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
        rw [show (R_ext_L i0) ^ 3 = (R_ext_L i0) ^ 2 * R_ext_L i0 by ring,
            show (0 : ℤ) = 0 + 0 by omega]
        exact orderTop_mul_ge h2 h1
      have hprod_eq : (M0.r (extEdge3 i0)) ^ 3 * (wS - uS i0) =
          (HahnSeries.C (α_L ^ 3) : LaurentSeries κ) * ((wS - uS i0) * (R_ext_L i0) ^ 3) := by
        rw [hr_rel, map_pow]; ring
      rw [hprod_eq, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          show ((k : ℤ) - 6 : ℤ) = ((k - 6 : ℕ) : ℤ) by omega]
      have hpow_k : c_z ^ k = c_z ^ 6 * c_z ^ (k - 6) := by
        rw [← pow_add, show 6 + (k - 6) = k by omega]
      have hsc := scaledSeq_mul c_z (orderTop_sub_ge hwS_nn (huS_nn i0)) hR3_nn (k - 6)
      dsimp only [scaledSeq] at hsc
      calc g * α_L * c_z ^ k *
              (α_L ^ 3 * ((wS - uS i0) * (R_ext_L i0) ^ 3).coeff ((k - 6 : ℕ) : ℤ))
          = (α_L ^ 3 * c_z ^ 6) *
              ((g * α_L) * (c_z ^ (k - 6) *
                ((wS - uS i0) * (R_ext_L i0) ^ 3).coeff ((k - 6 : ℕ) : ℤ))) := by
            rw [hpow_k]; ring
        _ = _ := by
            rw [hα3c6, hsc, cauchySeq, cauchySeq, finSum_eq_sum_range, finSum_eq_sum_range,
                Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hcExt_eq]; dsimp only [scaledSeq]; ring
  -- Circular Newton equations for `(P_seq (uP i), M_seq (uM i))` and `(P_seq wP, M_seq wM)`:
  have hNewt_u_gen : ∀ (g : κ) (qS : Fin 4 → LaurentSeries κ) (uS : Fin 3 → LaurentSeries κ)
      (wS : LaurentSeries κ)
      (huS_def : ∀ i : Fin 3, uS i = qS (idx3 i) + (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * qS 3)
      (hwS_def : wS = (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) * qS 3)
      (huS_ge2 : ∀ i : Fin 3, ((2 : ℤ) : WithTop ℤ) ≤ (uS i).orderTop)
      (hwS_nn : ((0 : ℤ) : WithTop ℤ) ≤ wS.orderTop)
      (hN0 : M0.Dt (M0.Dt (qS 0)) =
        (M0.r 0) ^ 3 * (qS 1 - qS 0) + (M0.r 1) ^ 3 * (qS 2 - qS 0) + (M0.r 2) ^ 3 * (qS 3 - qS 0))
      (hN1 : M0.Dt (M0.Dt (qS 1)) =
        -(M0.r 0) ^ 3 * (qS 1 - qS 0) + (M0.r 3) ^ 3 * (qS 2 - qS 1) + (M0.r 4) ^ 3 * (qS 3 - qS 1))
      (hN2 : M0.Dt (M0.Dt (qS 2)) =
        -(M0.r 1) ^ 3 * (qS 2 - qS 0) - (M0.r 3) ^ 3 * (qS 2 - qS 1) + (M0.r 5) ^ 3 * (qS 3 - qS 2))
      (hN3 : M0.Dt (M0.Dt (qS 3)) =
        -(M0.r 2) ^ 3 * (qS 3 - qS 0) - (M0.r 4) ^ 3 * (qS 3 - qS 1) - (M0.r 5) ^ 3 * (qS 3 - qS 2)),
      let seqU := fun (i : Fin 3) (k : ℕ) => g * α_L * c_z ^ k * (uS i).coeff (k : ℤ)
      let seqW := fun (k : ℕ) => g * α_L * c_z ^ k * wS.coeff (k : ℤ)
      let fInt := fun (e i0 j0 : Fin 3) k =>
        cauchySeq (fun m => seqU j0 (m + 2) - seqU i0 (m + 2)) (cInt_seq e) (k - 2)
      let extT := fun i0 k =>
        if k < 6 then (0 : κ) else cauchySeq (fun m => seqW m - seqU i0 m) (cExt_seq i0) (k - 6)
      let avgT := fun k => (3 : κ)⁻¹ * (extT 0 k + extT 1 k + extT 2 k)
      (∀ (i : Fin 3) (k : ℕ), 3 ≤ k →
        let fNode := match i with
          | 0 => fInt 0 0 1 k + fInt 1 0 2 k
          | 1 => -fInt 0 0 1 k + fInt 2 1 2 k
          | 2 => -fInt 1 0 2 k - fInt 2 1 2 k
        ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * seqU i k =
          (2 : κ) * (27 : κ)⁻¹ * (fNode + (extT i k - avgT k))) ∧
      (∀ k : ℕ, 4 ≤ k →
        ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * seqW k = -((8 : κ) * (27 : κ)⁻¹) * avgT k) := by
    intro g qS uS wS huS_def hwS_def huS_ge2 hwS_nn hN0 hN1 hN2 hN3 seqU seqW fInt extT avgT
    have huS_nn : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (uS i).orderTop := fun i =>
      (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)).trans (huS_ge2 i)
    have hdiff_u : ∀ i0 j0 : Fin 3, qS (idx3 j0) - qS (idx3 i0) = uS j0 - uS i0 := fun i0 j0 => by
      rw [huS_def j0, huS_def i0]; ring
    have hdiff_w : ∀ i0 : Fin 3, qS 3 - qS (idx3 i0) = wS - uS i0 := fun i0 => by
      rw [hwS_def, huS_def i0, hc43_L]; ring
    have hseq_sub_u : ∀ (i0 j0 : Fin 3) (m : ℕ),
        g * α_L * c_z ^ m * (uS j0 - uS i0).coeff (m : ℤ) = seqU j0 m - seqU i0 m :=
      fun i0 j0 m => by dsimp only [seqU]; rw [HahnSeries.coeff_sub]; ring
    have hseq_sub_w : ∀ (i0 : Fin 3) (m : ℕ),
        g * α_L * c_z ^ m * (wS - uS i0).coeff (m : ℤ) = seqW m - seqU i0 m :=
      fun i0 m => by dsimp only [seqW, seqU]; rw [HahnSeries.coeff_sub]; ring
    have hfInt_c : ∀ (e i0 j0 : Fin 3) (k : ℕ), 2 ≤ k →
        g * α_L * c_z ^ k *
          ((M0.r (intEdge3 e)) ^ 3 * (qS (idx3 j0) - qS (idx3 i0))).coeff ((k : ℤ) - 6) =
        (2 : κ) * (27 : κ)⁻¹ * fInt e i0 j0 k := by
      intro e i0 j0 k hk
      rw [hdiff_u i0 j0, hint_force_coeff g uS huS_ge2 e i0 j0 k hk]
      dsimp only [fInt]
      simp_rw [hseq_sub_u i0 j0]
    have hext_c : ∀ (i0 : Fin 3) (k : ℕ),
        g * α_L * c_z ^ k *
          ((M0.r (extEdge3 i0)) ^ 3 * (qS 3 - qS (idx3 i0))).coeff ((k : ℤ) - 6) =
        (2 : κ) * (27 : κ)⁻¹ * extT i0 k := by
      intro i0 k
      rw [hdiff_w i0, hext_force_coeff g wS uS hwS_nn huS_nn i0 k]
      dsimp only [extT]
      simp_rw [hseq_sub_w i0]
    constructor
    · intro i k hk
      have hk2 : 2 ≤ k := by omega
      have hDt_u : M0.Dt (M0.Dt (uS i)) =
          M0.Dt (M0.Dt (qS (idx3 i))) +
            (HahnSeries.C ((3 : κ)⁻¹) : LaurentSeries κ) * M0.Dt (M0.Dt (qS 3)) := by
        rw [huS_def i, M0.Dt_add, M0.Dt_add, M0.Dt_C_mul, M0.Dt_C_mul]
      have hscale := hDt2_scale g (uS i) k
      rw [hDt_u, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
          sub_zero, hN3] at hscale
      simp only [HahnSeries.coeff_sub] at hscale
      have h3_c : g * α_L * c_z ^ k * ((3 : κ)⁻¹ *
          ((-(M0.r 2) ^ 3 * (qS 3 - qS 0)).coeff ((k : ℤ) - 6) -
            ((M0.r 4) ^ 3 * (qS 3 - qS 1)).coeff ((k : ℤ) - 6) -
            ((M0.r 5) ^ 3 * (qS 3 - qS 2)).coeff ((k : ℤ) - 6))) =
          -((2 : κ) * (27 : κ)⁻¹) * avgT k := by
        have hneg : (-(M0.r 2) ^ 3 * (qS 3 - qS 0)).coeff ((k : ℤ) - 6) =
            -((M0.r 2) ^ 3 * (qS 3 - qS 0)).coeff ((k : ℤ) - 6) := by
          rw [show -(M0.r 2) ^ 3 * (qS 3 - qS 0) = -((M0.r 2) ^ 3 * (qS 3 - qS 0)) by ring,
              HahnSeries.coeff_neg]
        rw [hneg]
        have he0 := hext_c 0 k; have he1 := hext_c 1 k; have he2 := hext_c 2 k
        dsimp only [extEdge3, idx3] at he0 he1 he2
        dsimp only [avgT]
        linear_combination -(3 : κ)⁻¹ * (he0 + he1 + he2)
      rcases hi_cases i with rfl | rfl | rfl
      · dsimp only [idx3] at hscale ⊢
        rw [hN0, HahnSeries.coeff_add, HahnSeries.coeff_add] at hscale
        have hi0 := hfInt_c 0 0 1 k hk2; have hi1 := hfInt_c 1 0 2 k hk2
        have he0 := hext_c 0 k
        dsimp only [intEdge3, extEdge3, idx3] at hi0 hi1 he0
        linear_combination -hscale + hi0 + hi1 + he0 + h3_c
      · dsimp only [idx3] at hscale ⊢
        rw [hN1, HahnSeries.coeff_add, HahnSeries.coeff_add,
            show -(M0.r 0) ^ 3 * (qS 1 - qS 0) = -((M0.r 0) ^ 3 * (qS 1 - qS 0)) by ring,
            HahnSeries.coeff_neg] at hscale
        have hi0 := hfInt_c 0 0 1 k hk2; have hi2 := hfInt_c 2 1 2 k hk2
        have he1 := hext_c 1 k
        dsimp only [intEdge3, extEdge3, idx3] at hi0 hi2 he1
        linear_combination -hscale - hi0 + hi2 + he1 + h3_c
      · dsimp only [idx3] at hscale ⊢
        rw [hN2, HahnSeries.coeff_add, HahnSeries.coeff_sub,
            show -(M0.r 1) ^ 3 * (qS 2 - qS 0) = -((M0.r 1) ^ 3 * (qS 2 - qS 0)) by ring,
            HahnSeries.coeff_neg] at hscale
        have hi1 := hfInt_c 1 0 2 k hk2; have hi2 := hfInt_c 2 1 2 k hk2
        have he2 := hext_c 2 k
        dsimp only [intEdge3, extEdge3, idx3] at hi1 hi2 he2
        linear_combination -hscale - hi1 - hi2 + he2 + h3_c
    · intro k _hk
      have hDt_w : M0.Dt (M0.Dt wS) =
          (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) * M0.Dt (M0.Dt (qS 3)) := by
        rw [hwS_def, M0.Dt_C_mul, M0.Dt_C_mul]
      have hscale := hDt2_scale g wS k
      rw [hDt_w, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, hN3,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          show -(M0.r 2) ^ 3 * (qS 3 - qS 0) = -((M0.r 2) ^ 3 * (qS 3 - qS 0)) by ring,
          HahnSeries.coeff_neg] at hscale
      have he0 := hext_c 0 k; have he1 := hext_c 1 k; have he2 := hext_c 2 k
      dsimp only [extEdge3, idx3] at he0 he1 he2
      dsimp only [avgT]
      linear_combination -hscale - ((4 : κ) * (3 : κ)⁻¹) * (he0 + he1 + he2)
  obtain ⟨hNuP, hNwP⟩ := hNewt_u_gen b1 M0.qP uP wP (fun _ => rfl) rfl huP_ge2 hwP_nn
    hNP0 hNP1 hNP2 hNP3
  obtain ⟨hNuM, hNwM⟩ := hNewt_u_gen b1⁻¹ M0.qM uM wM (fun _ => rfl) rfl huM_ge2 hwM_nn
    hNM0 hNM1 hNM2 hNM3
  -- Assemble `J : TrueTripleJetData κ` and conclude `False`:
  have hlin_cauchy : ∀ (aP aM c : ℕ → κ) (d : ℕ),
      (2 : κ)⁻¹ * (cauchySeq aP c d + cauchySeq aM c d) =
        cauchySeq (fun m => (2 : κ)⁻¹ * (aP m + aM m)) c d ∧
      -(2 : κ)⁻¹ * i_κ * (cauchySeq aP c d - cauchySeq aM c d) =
        cauchySeq (fun m => -(2 : κ)⁻¹ * i_κ * (aP m - aM m)) c d := by
    intro aP aM c d
    simp only [cauchySeq, finSum_eq_sum_range, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact ⟨Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_congr rfl fun _ _ => by ring⟩
  let J : TrueTripleJetData κ :=
    { ω := ω
      x := x
      y := y
      o := o
      ε := ε
      ux := ux
      uy := uy
      wx := wx
      wy := wy
      rInt := rInt
      rExt := rExt
      hω := hω
      hunit := hunit
      hε := hε
      hux0 := hux0
      huy0 := huy0
      hux1 := hux1
      huy1 := huy1
      hux2_0 := hux2_0
      hux2_1 := hux2_1
      hux2_2 := hux2_2
      huy2 := huy2
      hwx0 := rfl
      hwy0 := rfl
      hwx1 := hwx1
      hwy1 := hwy1
      hwx2 := hwx2
      hwy2 := hwy2
      hwx3 := hwx3
      hwy3 := hwy3
      hsum_ux := hsum_ux
      hsum_uy := hsum_uy
      hrInt0_0 := hrInt0_0
      hrInt0_1 := hrInt0_1
      hrInt0_2 := hrInt0_2
      hrInt_rel := hrInt_rel
      hrExt0 := fun _ => rfl
      hrExt_rel := hrExt_rel
      hNewton_ux := fun i k hk => by
        have hp := hNuP i k hk; have hm := hNuM i k hk
        dsimp only [ux, wx, X_seq, P_seq, M_seq, cInt_seq, cExt_seq] at hp hm ⊢
        have hc0 := (hlin_cauchy (fun m => P_seq (uP 1) (m + 2) - P_seq (uP 0) (m + 2))
          (fun m => M_seq (uM 1) (m + 2) - M_seq (uM 0) (m + 2)) (cInt_seq 0) (k - 2)).1
        have hc1 := (hlin_cauchy (fun m => P_seq (uP 2) (m + 2) - P_seq (uP 0) (m + 2))
          (fun m => M_seq (uM 2) (m + 2) - M_seq (uM 0) (m + 2)) (cInt_seq 1) (k - 2)).1
        have hc2 := (hlin_cauchy (fun m => P_seq (uP 2) (m + 2) - P_seq (uP 1) (m + 2))
          (fun m => M_seq (uM 2) (m + 2) - M_seq (uM 1) (m + 2)) (cInt_seq 2) (k - 2)).1
        have hsub_x : ∀ (i0 j0 : Fin 3) (m : ℕ),
            (2 : κ)⁻¹ * ((P_seq (uP j0) m - P_seq (uP i0) m) +
              (M_seq (uM j0) m - M_seq (uM i0) m)) =
            (2 : κ)⁻¹ * (P_seq (uP j0) m + M_seq (uM j0) m) -
              (2 : κ)⁻¹ * (P_seq (uP i0) m + M_seq (uM i0) m) := fun _ _ _ => by ring
        have hsub_wx : ∀ (i0 : Fin 3) (m : ℕ),
            (2 : κ)⁻¹ * ((P_seq wP m - P_seq (uP i0) m) +
              (M_seq wM m - M_seq (uM i0) m)) =
            (2 : κ)⁻¹ * (P_seq wP m + M_seq wM m) -
              (2 : κ)⁻¹ * (P_seq (uP i0) m + M_seq (uM i0) m) := fun _ _ => by ring
        simp_rw [hsub_x] at hc0 hc1 hc2
        by_cases hk6 : k < 6
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          rcases hi_cases i with rfl | rfl | rfl <;>
            [linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) * (hc0 + hc1);
             linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) * (-hc0 + hc2);
             linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) * (-hc1 - hc2)]
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          have he0 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 0) m)
            (fun m => M_seq wM m - M_seq (uM 0) m) (cExt_seq 0) (k - 6)).1
          have he1 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 1) m)
            (fun m => M_seq wM m - M_seq (uM 1) m) (cExt_seq 1) (k - 6)).1
          have he2 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 2) m)
            (fun m => M_seq wM m - M_seq (uM 2) m) (cExt_seq 2) (k - 6)).1
          simp_rw [hsub_wx] at he0 he1 he2
          rcases hi_cases i with rfl | rfl | rfl
          · linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (hc0 + hc1 + he0 - (3 : κ)⁻¹ * (he0 + he1 + he2))
          · linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (-hc0 + hc2 + he1 - (3 : κ)⁻¹ * (he0 + he1 + he2))
          · linear_combination (2 : κ)⁻¹ * (hp + hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (-hc1 - hc2 + he2 - (3 : κ)⁻¹ * (he0 + he1 + he2))
      hNewton_uy := fun i k hk => by
        have hp := hNuP i k hk; have hm := hNuM i k hk
        dsimp only [uy, wy, Y_seq, P_seq, M_seq, cInt_seq, cExt_seq] at hp hm ⊢
        have hc0 := (hlin_cauchy (fun m => P_seq (uP 1) (m + 2) - P_seq (uP 0) (m + 2))
          (fun m => M_seq (uM 1) (m + 2) - M_seq (uM 0) (m + 2)) (cInt_seq 0) (k - 2)).2
        have hc1 := (hlin_cauchy (fun m => P_seq (uP 2) (m + 2) - P_seq (uP 0) (m + 2))
          (fun m => M_seq (uM 2) (m + 2) - M_seq (uM 0) (m + 2)) (cInt_seq 1) (k - 2)).2
        have hc2 := (hlin_cauchy (fun m => P_seq (uP 2) (m + 2) - P_seq (uP 1) (m + 2))
          (fun m => M_seq (uM 2) (m + 2) - M_seq (uM 1) (m + 2)) (cInt_seq 2) (k - 2)).2
        have hsub_y : ∀ (i0 j0 : Fin 3) (m : ℕ),
            -(2 : κ)⁻¹ * i_κ * ((P_seq (uP j0) m - P_seq (uP i0) m) -
              (M_seq (uM j0) m - M_seq (uM i0) m)) =
            -(2 : κ)⁻¹ * i_κ * (P_seq (uP j0) m - M_seq (uM j0) m) -
              (-(2 : κ)⁻¹ * i_κ * (P_seq (uP i0) m - M_seq (uM i0) m)) := fun _ _ _ => by ring
        have hsub_wy : ∀ (i0 : Fin 3) (m : ℕ),
            -(2 : κ)⁻¹ * i_κ * ((P_seq wP m - P_seq (uP i0) m) -
              (M_seq wM m - M_seq (uM i0) m)) =
            -(2 : κ)⁻¹ * i_κ * (P_seq wP m - M_seq wM m) -
              (-(2 : κ)⁻¹ * i_κ * (P_seq (uP i0) m - M_seq (uM i0) m)) := fun _ _ => by ring
        simp_rw [hsub_y] at hc0 hc1 hc2
        by_cases hk6 : k < 6
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          rcases hi_cases i with rfl | rfl | rfl <;>
            [linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) * (hc0 + hc1);
             linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) * (-hc0 + hc2);
             linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) * (-hc1 - hc2)]
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          have he0 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 0) m)
            (fun m => M_seq wM m - M_seq (uM 0) m) (cExt_seq 0) (k - 6)).2
          have he1 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 1) m)
            (fun m => M_seq wM m - M_seq (uM 1) m) (cExt_seq 1) (k - 6)).2
          have he2 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 2) m)
            (fun m => M_seq wM m - M_seq (uM 2) m) (cExt_seq 2) (k - 6)).2
          simp_rw [hsub_wy] at he0 he1 he2
          rcases hi_cases i with rfl | rfl | rfl
          · linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (hc0 + hc1 + he0 - (3 : κ)⁻¹ * (he0 + he1 + he2))
          · linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (-hc0 + hc2 + he1 - (3 : κ)⁻¹ * (he0 + he1 + he2))
          · linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) + ((2 : κ) * (27 : κ)⁻¹) *
              (-hc1 - hc2 + he2 - (3 : κ)⁻¹ * (he0 + he1 + he2))
      hNewton_wx := fun k hk => by
        have hp := hNwP k hk; have hm := hNwM k hk
        dsimp only [ux, wx, X_seq, P_seq, M_seq, cExt_seq] at hp hm ⊢
        have hsub_wx : ∀ (i0 : Fin 3) (m : ℕ),
            (2 : κ)⁻¹ * ((P_seq wP m - P_seq (uP i0) m) +
              (M_seq wM m - M_seq (uM i0) m)) =
            (2 : κ)⁻¹ * (P_seq wP m + M_seq wM m) -
              (2 : κ)⁻¹ * (P_seq (uP i0) m + M_seq (uM i0) m) := fun _ _ => by ring
        by_cases hk6 : k < 6
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          linear_combination (2 : κ)⁻¹ * (hp + hm)
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          have he0 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 0) m)
            (fun m => M_seq wM m - M_seq (uM 0) m) (cExt_seq 0) (k - 6)).1
          have he1 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 1) m)
            (fun m => M_seq wM m - M_seq (uM 1) m) (cExt_seq 1) (k - 6)).1
          have he2 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 2) m)
            (fun m => M_seq wM m - M_seq (uM 2) m) (cExt_seq 2) (k - 6)).1
          simp_rw [hsub_wx] at he0 he1 he2
          linear_combination (2 : κ)⁻¹ * (hp + hm) - ((8 : κ) * (27 : κ)⁻¹) *
            ((3 : κ)⁻¹ * (he0 + he1 + he2))
      hNewton_wy := fun k hk => by
        have hp := hNwP k hk; have hm := hNwM k hk
        dsimp only [uy, wy, Y_seq, P_seq, M_seq, cExt_seq] at hp hm ⊢
        have hsub_wy : ∀ (i0 : Fin 3) (m : ℕ),
            -(2 : κ)⁻¹ * i_κ * ((P_seq wP m - P_seq (uP i0) m) -
              (M_seq wM m - M_seq (uM i0) m)) =
            -(2 : κ)⁻¹ * i_κ * (P_seq wP m - M_seq wM m) -
              (-(2 : κ)⁻¹ * i_κ * (P_seq (uP i0) m - M_seq (uM i0) m)) := fun _ _ => by ring
        by_cases hk6 : k < 6
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm)
        · simp only [hk6, ↓reduceIte] at hp hm ⊢
          have he0 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 0) m)
            (fun m => M_seq wM m - M_seq (uM 0) m) (cExt_seq 0) (k - 6)).2
          have he1 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 1) m)
            (fun m => M_seq wM m - M_seq (uM 1) m) (cExt_seq 1) (k - 6)).2
          have he2 := (hlin_cauchy (fun m => P_seq wP m - P_seq (uP 2) m)
            (fun m => M_seq wM m - M_seq (uM 2) m) (cExt_seq 2) (k - 6)).2
          simp_rw [hsub_wy] at he0 he1 he2
          linear_combination -(2 : κ)⁻¹ * i_κ * (hp - hm) - ((8 : κ) * (27 : κ)⁻¹) *
            ((3 : κ)⁻¹ * (he0 + he1 + he2))
      hinertia := fun k hk => by
        have hjoin : ∀ (a b : ℕ → κ),
            cauchySeq a a k + cauchySeq b b k =
              finSum (fun m => a m * a (k - m) + b m * b (k - m)) k := fun a b => by
          simp only [cauchySeq, finSum_eq_sum_range, ← Finset.sum_add_distrib]
        rw [hjoin (ux 0) (uy 0), hjoin (ux 1) (uy 1), hjoin (ux 2) (uy 2), hjoin wx wy,
            hPM_mul (huP_nn 0) (huM_nn 0) k, hPM_mul (huP_nn 1) (huM_nn 1) k,
            hPM_mul (huP_nn 2) (huM_nn 2) k, hPM_mul hwP_nn hwM_nn k]
        have hc := congrArg (fun s : LaurentSeries κ => s.coeff (k : ℤ)) hinertia_u_w
        simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
          sub_zero] at hc
        have h1_ck : (1 : LaurentSeries κ).coeff (k : ℤ) = 0 := by
          rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
              HahnSeries.coeff_single_of_ne (by omega)]
        rw [h1_ck] at hc
        dsimp only [scaledSeq]
        linear_combination (α_L ^ 2 * c_z ^ k) * hc }
  exact J.false

end TrueTripleExclusion

end FiniteInertialLaurentModel

end Saari.EqualMass
