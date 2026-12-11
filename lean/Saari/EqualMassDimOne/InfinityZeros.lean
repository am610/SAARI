import Saari.EqualMassDimOne.InfinityZerosBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d ∈ {1, 2}`): Section 8.2 Completion — Four-Pole & Three-Pole Star Exclusions and No Distance Zeros at Shape Infinity (`0 sorry`)

Completes Section 8.2 (`saari_equal_mass.tex:4907–5135`) polymorphically over any
`[Field κ] [CharZero κ] [Algebra ℂ κ]`:
- **Section 4:** Exclusion of 4 maximal poles (adjacent missing `{0, 1}` & complementary missing
  `{0, 5}`) with any distance zero (`s ≥ 1`).
- **Section 5:** Exclusion of 3 maximal poles (star `{2, 4, 5}`) with any distance zero (`s ≥ 1`),
  closing `CovariantCircularArc.no_distance_zeros_at_shape_infinity` and
  `LaurentPhaseArc.no_distance_zeros_at_shape_infinity`.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors Classical
open Finset Set

namespace Saari.EqualMass

namespace CovariantCircularArc

private lemma fin4_mk0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
private lemma fin4_mk1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
private lemma fin4_mk2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (C : CovariantCircularArc κ)

/-! ## 4. Exclusion of Four Maximal Poles + Any Distance Zero (`saari_equal_mass.tex:4907–4968`, `0 sorry`) -/

/-- Exclude 4 maximal poles with adjacent missing edges `{0, 1}` (`(0,1)` and `(0,2)` have order `s`,
while `(0,3), (1,2), (1,3), (2,3)` have order `-n`). -/
theorem exclude_four_max_poles_adj
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hz0 : (C.dM 0 1).order = s) (hz1 : (C.dM 0 2).order = s)
    (hp2 : (C.dM 0 3).order = -n) (hp3 : (C.dM 1 2).order = -n)
    (hp4 : (C.dM 1 3).order = -n) (hp5 : (C.dM 2 3).order = -n) : False := by
  have hne12 : (1 : Fin 4) ≠ 2 := by decide
  let R0 := C.reorient hne12
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne12 hn hmin hp3
  obtain ⟨_, _, _, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hPM0
  have hd12_ne : (C.dM 1 2).coeff (-n) ≠ 0 := by
    rw [← hp3]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne12)
  have hZ01_0 : ((R0.qP 1).coeff (-n) - (R0.qP 0).coeff (-n)) *
      ((R0.qM 1).coeff (-n) - (R0.qM 0).coeff (-n)) = 0 := by
    rw [hPM0 0 1]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM 0 1).orderTop + (C.dM 0 1).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  let R : CovariantCircularArc κ :=
    if (R0.qP 1).coeff (-n) - (R0.qP 0).coeff (-n) = 0 then R0 else R0.conjSwap
  have hR_dM : R.dM = C.dM := by dsimp [R]; split_ifs <;> rfl
  have hR_rM : R.rM = C.rM := by dsimp [R]; split_ifs <;> rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  let d : κ := (C.dM 1 2).coeff (-n)
  have hd_rel : (R.qP 2).coeff (-n) - (R.qP 1).coeff (-n) = d ∧
      (R.qM 2).coeff (-n) - (R.qM 1).coeff (-n) = d := by
    have h1 : (R0.qP 2).coeff (-n) - (R0.qP 1).coeff (-n) = d := by
      dsimp [d]; rw [← HahnSeries.coeff_sub, C.reorient_qP_sub hne12]
    have h2 : (R0.qM 2).coeff (-n) - (R0.qM 1).coeff (-n) = d := by
      dsimp [d]; rw [← HahnSeries.coeff_sub, C.reorient_qM_sub hne12]
    dsimp [R]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hP01_eq : (R.qP 0).coeff (-n) = (R.qP 1).coeff (-n) := by
    dsimp [R]
    split_ifs with h
    · exact (sub_eq_zero.mp h).symm
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp hZ01_0).resolve_left h)).symm
  obtain ⟨hsumP, hsumM, hIn0, hPM, _, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hIn0 hPM
  have hM02_eq : (R.qM 0).coeff (-n) = (R.qM 2).coeff (-n) := by
    have hz02 : ((R.qP 2).coeff (-n) - (R.qP 0).coeff (-n)) *
        ((R.qM 2).coeff (-n) - (R.qM 0).coeff (-n)) = 0 := by
      rw [hPM 0 2, hR_dM]
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
      rw [sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    rw [hP01_eq, hd_rel.1] at hz02
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz02).resolve_left hd12_ne)).symm
  rw [Fin.sum_univ_four] at hsumP hsumM hIn0
  have hP3M3 : 4 * (R.qP 3).coeff (-n) * (R.qM 3).coeff (-n) = -d ^ 2 := by
    have hp2_e : (R.qP 2).coeff (-n) = (R.qP 1).coeff (-n) + d := by linear_combination hd_rel.1
    have hm1_e : (R.qM 1).coeff (-n) = (R.qM 2).coeff (-n) - d := by linear_combination -hd_rel.2
    have hp3_e : (R.qP 3).coeff (-n) = -3 * (R.qP 1).coeff (-n) - d := by
      rw [hP01_eq, hp2_e] at hsumP; linear_combination hsumP
    have hm3_e : (R.qM 3).coeff (-n) = -3 * (R.qM 2).coeff (-n) + d := by
      rw [hM02_eq, hm1_e] at hsumM; linear_combination hsumM
    rw [hP01_eq, hp2_e, hM02_eq, hm1_e] at hIn0
    linear_combination 3 * hIn0 + ((R.qM 3).coeff (-n) * hp3_e -
      (3 * (R.qP 1).coeff (-n) + d) * hm3_e)
  have hP3_ne : (R.qP 3).coeff (-n) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hP3M3
    exact pow_ne_zero 2 hd12_ne (neg_eq_zero.mp hP3M3.symm)
  have hM3_ne : (R.qM 3).coeff (-n) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hP3M3
    exact pow_ne_zero 2 hd12_ne (neg_eq_zero.mp hP3M3.symm)
  obtain ⟨hqP3_ne, hqP3_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hPR 3, hP3_ne⟩
  have hW_weak : ((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 3))).orderTop := by
    rw [R.Dp_sq_qP 3]
    refine orderTop_sum_ge (Finset.univ.erase 3) _ (2 * n) fun j hj => ?_
    have hj3 : j ≠ 3 := Finset.ne_of_mem_erase hj
    have hr_n : (R.rM 3 j).order = n := by
      rw [hR_rM, (C.order_rM hj3.symm).1, C.hd_comm 3 j]
      fin_cases j <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] at *
      · rw [hp2]; ring
      · rw [hp4]; ring
      · rw [hp5]; ring
      · exact absurd rfl hj3
    have hr_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 3 j).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hj3.symm), hr_n]
    have hr3_ge : ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM 3 j) ^ 3).orderTop := by
      have hm := orderTop_mul_ge (orderTop_mul_ge hr_ge hr_ge) hr_ge
      rw [show R.rM 3 j * R.rM 3 j * R.rM 3 j = (R.rM 3 j) ^ 3 by ring,
          show ((n + n) + n : ℤ) = 3 * n by omega] at hm
      exact hm
    have hm := orderTop_mul_ge hr3_ge (orderTop_sub_ge (hPR j) (hPR 3))
    rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
  obtain ⟨_, hα⟩ := R.sundman_angular_bound_of_weak_coord hn (by omega : (0 : ℤ) ≤ n) le_rfl
    hPR hMR hqP3_ne hqP3_ord (Or.inl rfl) hW_weak
  have hmaxR : ∀ a b : Fin 4, a ≠ b → (R.dM a b).order ≤ s := by rw [hR_dM]; exact hmax
  have hu03 : R.uLeadZero s 0 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu12 : R.uLeadZero s 1 2 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu13 : R.uLeadZero s 1 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu23 : R.uLeadZero s 2 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu02_nz : R.uLeadZero s 0 2 ≠ 0 :=
    (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mpr (by rw [hR_dM]; exact hz1)
  have hFP2_nz : (∑ j : Fin 4, (R.uLeadZero s 2 j) ^ 3 *
      ((R.qP j).coeff (-n) - (R.qP 2).coeff (-n))) ≠ 0 := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 0, R.uLeadZero_comm s 2 1,
        hu12, hu23, hP01_eq]
    have hrew : (R.uLeadZero s 0 2) ^ 3 * ((R.qP 1).coeff (-n) - (R.qP 2).coeff (-n)) +
        0 ^ 3 * ((R.qP 1).coeff (-n) - (R.qP 2).coeff (-n)) +
        0 ^ 3 * ((R.qP 2).coeff (-n) - (R.qP 2).coeff (-n)) +
        0 ^ 3 * ((R.qP 3).coeff (-n) - (R.qP 2).coeff (-n)) =
        (R.uLeadZero s 0 2) ^ 3 * (-d) := by
      linear_combination -(R.uLeadZero s 0 2) ^ 3 * hd_rel.1
    rw [hrew]
    exact mul_ne_zero (pow_ne_zero 3 hu02_nz) (neg_ne_zero.mpr hd12_ne)
  obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
    ⟨3, hP3_ne⟩ ⟨3, hM3_ne⟩ hα
  obtain ⟨_, hnot_both, hbalP, hbalM⟩ := hbal ⟨2, Or.inl hFP2_nz⟩
  have hP3_eq := hbalP 3
  rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 3 0, R.uLeadZero_comm s 3 1,
      R.uLeadZero_comm s 3 2, hu03, hu13, hu23] at hP3_eq
  have hP3_eq0 : R.τ_inv.coeff R.τ_inv.order ^ 2 *
      (((-n : ℤ) : κ) + (R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
      (((-n + R.τ_inv.order - 1 : ℤ) : κ) + (R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
      (R.qP 3).coeff (-n) = 0 := by linear_combination hP3_eq
  have hμP0 := (mul_eq_zero.mp hP3_eq0).resolve_right hP3_ne
  have hM3_eq := hbalM 3
  rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 3 0, R.uLeadZero_comm s 3 1,
      R.uLeadZero_comm s 3 2, hu03, hu13, hu23] at hM3_eq
  have hM3_eq0 : R.τ_inv.coeff R.τ_inv.order ^ 2 *
      (((-n : ℤ) : κ) - (R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
      (((-n + R.τ_inv.order - 1 : ℤ) : κ) - (R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
      (R.qM 3).coeff (-n) = 0 := by linear_combination hM3_eq
  have hμM0 := (mul_eq_zero.mp hM3_eq0).resolve_right hM3_ne
  exact hnot_both ⟨hμP0, hμM0⟩

/-- Exclude 4 maximal poles with complementary missing edges `{0, 5}` (`(0,1)` and `(2,3)` have
order `s`, while `(0,2), (0,3), (1,2), (1,3)` have order `-n`). -/
theorem exclude_four_max_poles_compl
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hz0 : (C.dM 0 1).order = s) (hz5 : (C.dM 2 3).order = s)
    (hp1 : (C.dM 0 2).order = -n) (hp2 : (C.dM 0 3).order = -n)
    (hp3 : (C.dM 1 2).order = -n) (hp4 : (C.dM 1 3).order = -n) : False := by
  have hne02 : (0 : Fin 4) ≠ 2 := by decide
  let R0 := C.reorient hne02
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne02 hn hmin hp1
  have hJac_in : ∀ (A : CovariantCircularArc κ),
      (-(A.qP 0 + A.qP 1)) * (-(A.qM 0 + A.qM 1)) =
        1 - HahnSeries.C ((2 : κ)⁻¹) * ((A.dM 0 1) ^ 2 + (A.dM 2 3) ^ 2) := fun A => by
    have hsP := A.hsum_qP; have hsM := A.hsum_qM; have hIn := A.hinertia
    rw [Fin.sum_univ_four] at hsP hsM hIn
    rw [A.hd_sq 0 1, A.hd_sq 2 3]
    have hc2 : HahnSeries.C ((2 : κ)⁻¹) * (2 : LaurentSeries κ) = 1 := by
      have h2 : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
        (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
      rw [h2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : κ) ≠ 0), map_one]
    apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
    linear_combination 2 * hIn + (A.qM 0 + A.qM 1) * hsP - (A.qP 2 + A.qP 3) * hsM +
      (((A.qP 1 - A.qP 0) * (A.qM 1 - A.qM 0)) + ((A.qP 3 - A.qP 2) * (A.qM 3 - A.qM 2))) * hc2
  have hWW_ord0 : ∀ (A : CovariantCircularArc κ), A.dM = C.dM →
      (-(A.qP 0 + A.qP 1)) ≠ 0 ∧ (-(A.qM 0 + A.qM 1)) ≠ 0 ∧
        (-(A.qP 0 + A.qP 1)).order + (-(A.qM 0 + A.qM 1)).order = 0 := by
    intro A hAd
    let prodW := (-(A.qP 0 + A.qP 1)) * (-(A.qM 0 + A.qM 1))
    have hZ01_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ ((A.dM 0 1) ^ 2).orderTop := by
      rw [hAd, sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), hz0,
          ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hZ23_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ ((A.dM 2 3) ^ 2).orderTop := by
      rw [hAd, sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), hz5,
          ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hrem_ge : ((2 * s : ℤ) : WithTop ℤ) ≤
        (HahnSeries.C ((2 : κ)⁻¹) * ((A.dM 0 1) ^ 2 + (A.dM 2 3) ^ 2)).orderTop := by
      have h1 := orderTop_mul_ge (orderTop_C_nonneg ((2 : κ)⁻¹)) (orderTop_add_ge hZ01_ge hZ23_ge)
      rwa [zero_add] at h1
    have hprod_ge : ((0 : ℤ) : WithTop ℤ) ≤ prodW.orderTop := by
      dsimp [prodW]; rw [hJac_in A]
      exact orderTop_sub_ge (by simp) (le_trans (WithTop.coe_le_coe.mpr (by omega)) hrem_ge)
    have hprod_c0 : prodW.coeff 0 = 1 := by
      dsimp [prodW]; rw [hJac_in A, HahnSeries.coeff_sub]
      have h0 : (HahnSeries.C ((2 : κ)⁻¹) * ((A.dM 0 1) ^ 2 + (A.dM 2 3) ^ 2)).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hrem_ge)
      have h1 : (1 : LaurentSeries κ).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
      rw [h1, h0, sub_zero]
    obtain ⟨hp_ne, hp_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨hprod_ge, by rw [hprod_c0]; exact one_ne_zero⟩
    have hne1 : -(A.qP 0 + A.qP 1) ≠ 0 := left_ne_zero_of_mul hp_ne
    have hne2 : -(A.qM 0 + A.qM 1) ≠ 0 := right_ne_zero_of_mul hp_ne
    rw [HahnSeries.order_mul hne1 hne2] at hp_ord
    exact ⟨hne1, hne2, hp_ord⟩
  let R : CovariantCircularArc κ :=
    if (-(R0.qM 0 + R0.qM 1)).order ≤ 0 then R0 else R0.conjSwap
  have hR_dM : R.dM = C.dM := by dsimp [R]; split_ifs <;> rfl
  have hR_rM : R.rM = C.rM := by dsimp [R]; split_ifs <;> rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  obtain ⟨_, _, hsum_R0⟩ := hWW_ord0 R0 rfl
  obtain ⟨hWP_ne, hWM_ne, hWW_sum⟩ := hWW_ord0 R hR_dM
  let W_P : LaurentSeries κ := -(R.qP 0 + R.qP 1)
  let W_M : LaurentSeries κ := -(R.qM 0 + R.qM 1)
  have hWM_nonpos : W_M.order ≤ 0 := by
    dsimp [W_M, R]
    split_ifs with h
    · exact h
    · change (-(R0.qP 0 + R0.qP 1)).order ≤ 0; omega
  let m : ℤ := -W_M.order
  have hm0 : 0 ≤ m := by dsimp [m]; omega
  have hWM_ord : W_M.order = -m := by dsimp [m]; omega
  have hWP_ord : W_P.order = m := by
    have hs : W_P.order + W_M.order = 0 := hWW_sum
    omega
  have hmn : m ≤ n := by
    have hge : ((-n : ℤ) : WithTop ℤ) ≤ W_M.orderTop := by
      dsimp [W_M]; rw [orderTop_neg_eq]; exact orderTop_add_ge (hMR 0) (hMR 1)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hWM_ne, hWM_ord, WithTop.coe_le_coe] at hge
    omega
  have hrcross3 : ∀ i ∈ ({0, 1} : Finset (Fin 4)), ∀ j ∈ ({2, 3} : Finset (Fin 4)),
      ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM i j) ^ 3).orderTop := by
    intro i hi j hj
    have hij : i ≠ j := by fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
    have hr_n : (R.rM i j).order = n := by
      rw [hR_rM, (C.order_rM hij).1]
      fin_cases i <;> fin_cases j <;> simp at hi hj <;>
        simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] at *
      · rw [hp1]; ring
      · rw [hp2]; ring
      · rw [hp3]; ring
      · rw [hp4]; ring
    have hr_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM i j).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hij), hr_n]
    have hm := orderTop_mul_ge (orderTop_mul_ge hr_ge hr_ge) hr_ge
    rwa [show R.rM i j * R.rM i j * R.rM i j = (R.rM i j) ^ 3 by ring,
         show ((n + n) + n : ℤ) = 3 * n by omega] at hm
  have hWP_weak : ((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω W_P)).orderTop := by
    have hcov_neg : ∀ (i_ω' f : LaurentSeries κ),
        covDeriv R.τ_inv i_ω' (-f) = -covDeriv R.τ_inv i_ω' f := by
      intro i_ω' f; dsimp [covDeriv]; rw [map_neg]; ring
    dsimp only [W_P]
    rw [hcov_neg, hcov_neg, orderTop_neg_eq, covDeriv_add, covDeriv_add,
        R.Dp_sq_qP 0, R.Dp_sq_qP 1]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, zero_add, add_zero]
    have hcancel : (((R.rM 0 1) ^ 3 * (R.qP 1 - R.qP 0) + (R.rM 0 2) ^ 3 * (R.qP 2 - R.qP 0) +
        (R.rM 0 3) ^ 3 * (R.qP 3 - R.qP 0)) +
      ((R.rM 1 0) ^ 3 * (R.qP 0 - R.qP 1) + (R.rM 1 2) ^ 3 * (R.qP 2 - R.qP 1) +
        (R.rM 1 3) ^ 3 * (R.qP 3 - R.qP 1))) =
      (R.rM 0 2) ^ 3 * (R.qP 2 - R.qP 0) + (R.rM 0 3) ^ 3 * (R.qP 3 - R.qP 0) +
      (R.rM 1 2) ^ 3 * (R.qP 2 - R.qP 1) + (R.rM 1 3) ^ 3 * (R.qP 3 - R.qP 1) := by
      rw [R.hr_comm 1 0]; ring
    rw [hcancel]
    have ht : ∀ (i j : Fin 4), i ∈ ({0, 1} : Finset (Fin 4)) → j ∈ ({2, 3} : Finset (Fin 4)) →
        ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM i j) ^ 3 * (R.qP j - R.qP i)).orderTop := by
      intro i j hi hj
      have hm := orderTop_mul_ge (hrcross3 i hi j hj) (orderTop_sub_ge (hPR j) (hPR i))
      rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
    exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge
      (ht 0 2 (by simp) (by simp)) (ht 0 3 (by simp) (by simp)))
      (ht 1 2 (by simp) (by simp))) (ht 1 3 (by simp) (by simp))
  have hWM_weak : ((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) W_M)).orderTop := by
    have hcov_neg : ∀ (i_ω' f : LaurentSeries κ),
        covDeriv R.τ_inv i_ω' (-f) = -covDeriv R.τ_inv i_ω' f := by
      intro i_ω' f; dsimp [covDeriv]; rw [map_neg]; ring
    dsimp only [W_M]
    rw [hcov_neg, hcov_neg, orderTop_neg_eq, covDeriv_add, covDeriv_add,
        R.Dm_sq_qM 0, R.Dm_sq_qM 1]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, zero_add, add_zero]
    have hcancel : (((R.rM 0 1) ^ 3 * (R.qM 1 - R.qM 0) + (R.rM 0 2) ^ 3 * (R.qM 2 - R.qM 0) +
        (R.rM 0 3) ^ 3 * (R.qM 3 - R.qM 0)) +
      ((R.rM 1 0) ^ 3 * (R.qM 0 - R.qM 1) + (R.rM 1 2) ^ 3 * (R.qM 2 - R.qM 1) +
        (R.rM 1 3) ^ 3 * (R.qM 3 - R.qM 1))) =
      (R.rM 0 2) ^ 3 * (R.qM 2 - R.qM 0) + (R.rM 0 3) ^ 3 * (R.qM 3 - R.qM 0) +
      (R.rM 1 2) ^ 3 * (R.qM 2 - R.qM 1) + (R.rM 1 3) ^ 3 * (R.qM 3 - R.qM 1) := by
      rw [R.hr_comm 1 0]; ring
    rw [hcancel]
    have ht : ∀ (i j : Fin 4), i ∈ ({0, 1} : Finset (Fin 4)) → j ∈ ({2, 3} : Finset (Fin 4)) →
        ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM i j) ^ 3 * (R.qM j - R.qM i)).orderTop := by
      intro i j hi hj
      have hm := orderTop_mul_ge (hrcross3 i hi j hj) (orderTop_sub_ge (hMR j) (hMR i))
      rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
    exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge
      (ht 0 2 (by simp) (by simp)) (ht 0 3 (by simp) (by simp)))
      (ht 1 2 (by simp) (by simp))) (ht 1 3 (by simp) (by simp))
  obtain ⟨_, hα⟩ := R.sundman_angular_bound_of_weak_coord hn hm0 hmn
    hPR hMR hWM_ne hWM_ord (Or.inr rfl) hWM_weak
  let u1 := R.qP 1 - R.qP 0
  let v1 := R.qM 1 - R.qM 0
  let u2 := R.qP 3 - R.qP 2
  let v2 := R.qM 3 - R.qM 2
  obtain ⟨hsumP, hsumM, _, hPM, hZ_sum, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hPM hZ_sum
  have hrel_nz : u1.coeff (-n) ≠ 0 ∨ v1.coeff (-n) ≠ 0 ∨
      u2.coeff (-n) ≠ 0 ∨ v2.coeff (-n) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    rcases hall0 with ⟨hu1_0, hv1_0, hu2_0, hv2_0⟩
    dsimp only [u1, v1, u2, v2] at hu1_0 hv1_0 hu2_0 hv2_0
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hu1_0 hv1_0 hu2_0 hv2_0
    have hZ01_0 : ((R.dM 0 1) ^ 2).coeff (-2 * n) = 0 := by
      rw [← hPM 0 1, hu1_0, sub_self, zero_mul]
    have hZ23_0 : ((R.dM 2 3) ^ 2).coeff (-2 * n) = 0 := by
      rw [← hPM 2 3, hu2_0, sub_self, zero_mul]
    have hZ_eq : ((R.dM 0 3) ^ 2).coeff (-2 * n) = ((R.dM 0 2) ^ 2).coeff (-2 * n) ∧
        ((R.dM 1 2) ^ 2).coeff (-2 * n) = ((R.dM 0 2) ^ 2).coeff (-2 * n) ∧
        ((R.dM 1 3) ^ 2).coeff (-2 * n) = ((R.dM 0 2) ^ 2).coeff (-2 * n) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hPM 0 3, ← hPM 0 2, hu2_0, hv2_0]
      · rw [← hPM 1 2, ← hPM 0 2, hu1_0, hv1_0]
      · rw [← hPM 1 3, ← hPM 0 2, hu1_0, hv1_0, hu2_0, hv2_0]
    rw [Fin.sum_univ_six] at hZ_sum
    dsimp [sqDistPair, Matrix.cons_val] at hZ_sum
    rw [hZ01_0, hZ23_0, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2] at hZ_sum
    have hZ02_0 : ((R.dM 0 2) ^ 2).coeff (-2 * n) = 0 :=
      (mul_eq_zero.mp (show (4 : κ) * ((R.dM 0 2) ^ 2).coeff (-2 * n) = 0 by
        linear_combination hZ_sum)).resolve_left (by norm_num)
    rw [hR_dM] at hZ02_0
    have hd02_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM 0 2).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hne02), hp1]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd02_ge hd02_ge]
      at hZ02_0
    have hc_ne : (C.dM 0 2).coeff (-n) ≠ 0 := by
      rw [← hp1]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne02)
    exact mul_ne_zero hc_ne hc_ne hZ02_0
  have hmaxR : ∀ a b : Fin 4, a ≠ b → (R.dM a b).order ≤ s := by rw [hR_dM]; exact hmax
  have hu02_z : R.uLeadZero s 0 2 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu03_z : R.uLeadZero s 0 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu12_z : R.uLeadZero s 1 2 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu13_z : R.uLeadZero s 1 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu01_nz : R.uLeadZero s 0 1 ≠ 0 :=
    (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mpr (by rw [hR_dM]; exact hz0)
  have hu23_nz : R.uLeadZero s 2 3 ≠ 0 :=
    (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mpr (by rw [hR_dM]; exact hz5)
  have hforce_nz : ∃ i : Fin 4,
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP i).coeff (-n))) ≠ 0 ∨
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM i).coeff (-n))) ≠ 0 := by
    rcases hrel_nz with h | h | h | h
    · refine ⟨0, Or.inl ?_⟩
      rw [Fin.sum_univ_four, R.uLeadZero_diag, hu02_z, hu03_z]
      dsimp only [u1] at h; rw [HahnSeries.coeff_sub] at h
      have hrew : 0 ^ 3 * ((R.qP 0).coeff (-n) - (R.qP 0).coeff (-n)) +
          (R.uLeadZero s 0 1) ^ 3 * ((R.qP 1).coeff (-n) - (R.qP 0).coeff (-n)) +
          0 ^ 3 * ((R.qP 2).coeff (-n) - (R.qP 0).coeff (-n)) +
          0 ^ 3 * ((R.qP 3).coeff (-n) - (R.qP 0).coeff (-n)) =
          (R.uLeadZero s 0 1) ^ 3 * ((R.qP 1).coeff (-n) - (R.qP 0).coeff (-n)) := by ring
      rw [hrew]; exact mul_ne_zero (pow_ne_zero 3 hu01_nz) h
    · refine ⟨0, Or.inr ?_⟩
      rw [Fin.sum_univ_four, R.uLeadZero_diag, hu02_z, hu03_z]
      dsimp only [v1] at h; rw [HahnSeries.coeff_sub] at h
      have hrew : 0 ^ 3 * ((R.qM 0).coeff (-n) - (R.qM 0).coeff (-n)) +
          (R.uLeadZero s 0 1) ^ 3 * ((R.qM 1).coeff (-n) - (R.qM 0).coeff (-n)) +
          0 ^ 3 * ((R.qM 2).coeff (-n) - (R.qM 0).coeff (-n)) +
          0 ^ 3 * ((R.qM 3).coeff (-n) - (R.qM 0).coeff (-n)) =
          (R.uLeadZero s 0 1) ^ 3 * ((R.qM 1).coeff (-n) - (R.qM 0).coeff (-n)) := by ring
      rw [hrew]; exact mul_ne_zero (pow_ne_zero 3 hu01_nz) h
    · refine ⟨2, Or.inl ?_⟩
      rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 0, R.uLeadZero_comm s 2 1,
          hu02_z, hu12_z]
      dsimp only [u2] at h; rw [HahnSeries.coeff_sub] at h
      have hrew : 0 ^ 3 * ((R.qP 0).coeff (-n) - (R.qP 2).coeff (-n)) +
          0 ^ 3 * ((R.qP 1).coeff (-n) - (R.qP 2).coeff (-n)) +
          0 ^ 3 * ((R.qP 2).coeff (-n) - (R.qP 2).coeff (-n)) +
          (R.uLeadZero s 2 3) ^ 3 * ((R.qP 3).coeff (-n) - (R.qP 2).coeff (-n)) =
          (R.uLeadZero s 2 3) ^ 3 * ((R.qP 3).coeff (-n) - (R.qP 2).coeff (-n)) := by ring
      rw [hrew]; exact mul_ne_zero (pow_ne_zero 3 hu23_nz) h
    · refine ⟨2, Or.inr ?_⟩
      rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 0, R.uLeadZero_comm s 2 1,
          hu02_z, hu12_z]
      dsimp only [v2] at h; rw [HahnSeries.coeff_sub] at h
      have hrew : 0 ^ 3 * ((R.qM 0).coeff (-n) - (R.qM 2).coeff (-n)) +
          0 ^ 3 * ((R.qM 1).coeff (-n) - (R.qM 2).coeff (-n)) +
          0 ^ 3 * ((R.qM 2).coeff (-n) - (R.qM 2).coeff (-n)) +
          (R.uLeadZero s 2 3) ^ 3 * ((R.qM 3).coeff (-n) - (R.qM 2).coeff (-n)) =
          (R.uLeadZero s 2 3) ^ 3 * ((R.qM 3).coeff (-n) - (R.qM 2).coeff (-n)) := by ring
      rw [hrew]; exact mul_ne_zero (pow_ne_zero 3 hu23_nz) h
  have hZ02_ne : ((R.dM 0 2) ^ 2).coeff (-2 * n) ≠ 0 := by
    rw [hR_dM]
    have hd02_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM 0 2).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hne02), hp1]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd02_ge hd02_ge]
    have hc : (C.dM 0 2).coeff (-n) ≠ 0 := by
      rw [← hp1]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne02)
    exact mul_ne_zero hc hc
  have hP_nz : ∃ i : Fin 4, (R.qP i).coeff (-n) ≠ 0 := by
    by_contra h0; push Not at h0
    apply hZ02_ne; rw [← hPM 0 2, h0 2, h0 0, sub_self, zero_mul]
  have hM_nz : ∃ j : Fin 4, (R.qM j).coeff (-n) ≠ 0 := by
    by_contra h0; push Not at h0
    apply hZ02_ne; rw [← hPM 0 2, h0 2, h0 0, sub_self, mul_zero]
  obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR hP_nz hM_nz hα
  obtain ⟨hk_eq, _, _, _⟩ := hbal hforce_nz
  let k := R.τ_inv.order
  let T_inv := R.τ_inv.coeff k
  let c_α := (R.i_ω * R.τ_inv⁻¹).coeff (-1)
  have hT_ne : T_inv ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr R.hτ_ne
  have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ ((-R.i_ω) * R.τ_inv⁻¹).orderTop := by
    rw [neg_mul, orderTop_neg_eq]; exact hα
  have hc_α_neg : ((-R.i_ω) * R.τ_inv⁻¹).coeff (-1) = -c_α := by
    rw [neg_mul, HahnSeries.coeff_neg]
  have hc_α_eq : (R.i_ω * R.τ_inv⁻¹).coeff (-1) = ((-m : ℤ) : κ) := by
    have hWP_ge : (m : WithTop ℤ) ≤ W_P.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hWP_ne, hWP_ord]
    have hWM_ge : ((-m : ℤ) : WithTop ℤ) ≤ W_M.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hWM_ne, hWM_ord]
    obtain ⟨_, hWP_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα hWP_ge
    obtain ⟨_, hWM_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg hWM_ge
    rw [hc_α_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hWM_c
    have h0P : (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω W_P)).coeff (m + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by dsimp [k] at hk_eq ⊢; omega)) hWP_weak)
    have h0M : (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) W_M)).coeff
        (-m + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by dsimp [k] at hk_eq ⊢; omega)) hWM_weak)
    rw [h0P] at hWP_c
    rw [h0M] at hWM_c
    have hWP_c_ne : W_P.coeff m ≠ 0 := by
      rw [← hWP_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hWP_ne
    have hWM_c_ne : W_M.coeff (-m) ≠ 0 := by
      rw [← hWM_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hWM_ne
    have hP_fac := (mul_eq_zero.mp hWP_c.symm).resolve_right hWP_c_ne
    have hM_fac := (mul_eq_zero.mp hWM_c.symm).resolve_right hWM_c_ne
    have hP_r : (m : κ) + c_α = 0 ∨ (((m + k - 1 : ℤ) : κ) + c_α) = 0 := by
      rcases mul_eq_zero.mp hP_fac with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hT_ne))
      · exact Or.inr h2
    have hM_r : ((-m : ℤ) : κ) - c_α = 0 ∨ (((-m + k - 1 : ℤ) : κ) - c_α) = 0 := by
      rcases mul_eq_zero.mp hM_fac with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hT_ne))
      · exact Or.inr h2
    change c_α = ((-m : ℤ) : κ)
    rcases hP_r with h1 | h1
    · push_cast at h1 ⊢; linear_combination h1
    · rcases hM_r with h2 | h2
      · push_cast at h2 ⊢; linear_combination -h2
      · exfalso
        have h2k : ((2 * k - 2 : ℤ) : κ) = 0 := by push_cast at h1 h2 ⊢; linear_combination h1 + h2
        have hz := Int.cast_eq_zero.mp h2k
        dsimp [k] at hk_eq hz; omega
  have hbin_order : ∀ (a b c1 c2 : Fin 4)
      (hab : a ≠ b) (hord_s : (R.dM a b).order = s)
      (ha_in : a ∈ ({0, 1} : Finset (Fin 4)) ∧ b ∈ ({0, 1} : Finset (Fin 4)) ∧
               c1 = 2 ∧ c2 = 3 ∨
               a ∈ ({2, 3} : Finset (Fin 4)) ∧ b ∈ ({2, 3} : Finset (Fin 4)) ∧
               c1 = 0 ∧ c2 = 1),
      (R.qP b - R.qP a).coeff (-n) = 0 ∧ (R.qM b - R.qM a).coeff (-n) = 0 := by
    intro a b c1 c2 hab hord_s ha_in
    let u := R.qP b - R.qP a
    let v := R.qM b - R.qM a
    have huv_eq : u * v = (R.dM a b) ^ 2 := (R.hd_sq a b).symm
    have hd_ne := R.dM_ne_zero hab
    have huv_ne : u * v ≠ 0 := by rw [huv_eq]; exact pow_ne_zero 2 hd_ne
    have hu_ne : u ≠ 0 := left_ne_zero_of_mul huv_ne
    have hv_ne : v ≠ 0 := right_ne_zero_of_mul huv_ne
    have huv_ord : u.order + v.order = 2 * s := by
      have ho := congrArg HahnSeries.order huv_eq
      rw [HahnSeries.order_mul hu_ne hv_ne, sq, HahnSeries.order_mul hd_ne hd_ne, hord_s] at ho
      omega
    have hu_ge_n : -n ≤ u.order := by
      have h := orderTop_sub_ge (hPR b) (hPR a)
      change ((-n : ℤ) : WithTop ℤ) ≤ u.orderTop at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne, WithTop.coe_le_coe] at h; exact h
    have hv_ge_n : -n ≤ v.order := by
      have h := orderTop_sub_ge (hMR b) (hMR a)
      change ((-n : ℤ) : WithTop ℤ) ≤ v.orderTop at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hv_ne, WithTop.coe_le_coe] at h; exact h
    have hrc_a : ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c1) ^ 3).orderTop ∧
        ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c2) ^ 3).orderTop ∧
        ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c1) ^ 3).orderTop ∧
        ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c2) ^ 3).orderTop := by
      rcases ha_in with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩
      · exact ⟨hrcross3 a ha 2 (by simp), hrcross3 a ha 3 (by simp),
               hrcross3 b hb 2 (by simp), hrcross3 b hb 3 (by simp)⟩
      · rw [R.hr_comm a 0, R.hr_comm a 1, R.hr_comm b 0, R.hr_comm b 1]
        exact ⟨hrcross3 0 (by simp) a ha, hrcross3 1 (by simp) a ha,
               hrcross3 0 (by simp) b hb, hrcross3 1 (by simp) b hb⟩
    have hDu_split : ∃ F_u : LaurentSeries κ,
        (((2 * n : ℤ) : WithTop ℤ) ≤ F_u.orderTop) ∧
        covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω u) =
          -2 * (R.rM a b) ^ 3 * u + F_u := by
      let F_u := ((R.rM b c1) ^ 3 * (R.qP c1 - R.qP b) + (R.rM b c2) ^ 3 * (R.qP c2 - R.qP b)) -
        ((R.rM a c1) ^ 3 * (R.qP c1 - R.qP a) + (R.rM a c2) ^ 3 * (R.qP c2 - R.qP a))
      refine ⟨F_u, ?_, ?_⟩
      · dsimp only [F_u]
        have h1 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c1) ^ 3 * (R.qP c1 - R.qP b)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.2.1 (orderTop_sub_ge (hPR c1) (hPR b))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h2 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c2) ^ 3 * (R.qP c2 - R.qP b)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.2.2 (orderTop_sub_ge (hPR c2) (hPR b))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h3 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c1) ^ 3 * (R.qP c1 - R.qP a)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.1 (orderTop_sub_ge (hPR c1) (hPR a))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h4 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c2) ^ 3 * (R.qP c2 - R.qP a)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.1 (orderTop_sub_ge (hPR c2) (hPR a))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        exact orderTop_sub_ge (orderTop_add_ge h1 h2) (orderTop_add_ge h3 h4)
      · dsimp only [u, F_u]
        rw [covDeriv_sub, covDeriv_sub, R.Dp_sq_qP b, R.Dp_sq_qP a]
        simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
        rcases ha_in with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ <;>
          (fin_cases a <;> fin_cases b <;> simp at ha hb hab <;>
            dsimp only <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] <;>
            (rw [Fin.sum_univ_four, Fin.sum_univ_four, R.hr_diag, R.hr_diag];
             (try rw [R.hr_comm 1 0]); (try rw [R.hr_comm 3 2]); ring))
    have hDv_split : ∃ F_v : LaurentSeries κ,
        (((2 * n : ℤ) : WithTop ℤ) ≤ F_v.orderTop) ∧
        covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) v) =
          -2 * (R.rM a b) ^ 3 * v + F_v := by
      let F_v := ((R.rM b c1) ^ 3 * (R.qM c1 - R.qM b) + (R.rM b c2) ^ 3 * (R.qM c2 - R.qM b)) -
        ((R.rM a c1) ^ 3 * (R.qM c1 - R.qM a) + (R.rM a c2) ^ 3 * (R.qM c2 - R.qM a))
      refine ⟨F_v, ?_, ?_⟩
      · dsimp only [F_v]
        have h1 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c1) ^ 3 * (R.qM c1 - R.qM b)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.2.1 (orderTop_sub_ge (hMR c1) (hMR b))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h2 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM b c2) ^ 3 * (R.qM c2 - R.qM b)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.2.2 (orderTop_sub_ge (hMR c2) (hMR b))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h3 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c1) ^ 3 * (R.qM c1 - R.qM a)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.1 (orderTop_sub_ge (hMR c1) (hMR a))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        have h4 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM a c2) ^ 3 * (R.qM c2 - R.qM a)).orderTop := by
          have hm := orderTop_mul_ge hrc_a.2.1 (orderTop_sub_ge (hMR c2) (hMR a))
          rwa [show (3 * n + -n : ℤ) = 2 * n by omega] at hm
        exact orderTop_sub_ge (orderTop_add_ge h1 h2) (orderTop_add_ge h3 h4)
      · dsimp only [v, F_v]
        rw [covDeriv_sub, covDeriv_sub, R.Dm_sq_qM b, R.Dm_sq_qM a]
        simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
        rcases ha_in with ⟨ha, hb, rfl, rfl⟩ | ⟨ha, hb, rfl, rfl⟩ <;>
          (fin_cases a <;> fin_cases b <;> simp at ha hb hab <;>
            dsimp only <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] <;>
            (rw [Fin.sum_univ_four, Fin.sum_univ_four, R.hr_diag, R.hr_diag];
             (try rw [R.hr_comm 1 0]); (try rw [R.hr_comm 3 2]); ring))
    obtain ⟨F_u, hFu_ge, hDu_eq⟩ := hDu_split
    obtain ⟨F_v, hFv_ge, hDv_eq⟩ := hDv_split
    have hrab1 := R.rM_orderTop_ge_neg_max hmaxR hab
    have hrab3 : (((-3 * s : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 3).orderTop) ∧
        ((R.rM a b) ^ 3).coeff (-3 * s) = (R.uLeadZero s a b) ^ 3 := by
      have hr2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 2).orderTop := by
        have hm := orderTop_mul_ge hrab1 hrab1
        rwa [← sq, show (-s + -s : ℤ) = -2 * s by omega] at hm
      have hr2c : ((R.rM a b) ^ 2).coeff (-2 * s) = (R.uLeadZero s a b) ^ 2 := by
        have hcm := coeff_mul_at_sum_orderTop hrab1 hrab1
        rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm
        exact hcm
      refine ⟨?_, ?_⟩
      · have hm := orderTop_mul_ge hr2 hrab1
        rwa [show (R.rM a b) ^ 2 * R.rM a b = (R.rM a b) ^ 3 by ring,
             show (-2 * s + -s : ℤ) = -3 * s by omega] at hm
      · have hcm := coeff_mul_at_sum_orderTop hr2 hrab1
        rw [show (R.rM a b) ^ 2 * R.rM a b = (R.rM a b) ^ 3 by ring,
            show (-2 * s + -s : ℤ) = -3 * s by omega, hr2c] at hcm
        rw [hcm]; dsimp [uLeadZero]; ring
    have hu_ord_ge : ((u.order : ℤ) : WithTop ℤ) ≤ u.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne]
    have hv_ord_ge : ((v.order : ℤ) : WithTop ℤ) ≤ v.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hv_ne]
    obtain ⟨_, hcu_lhs⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα hu_ord_ge
    obtain ⟨_, hcv_lhs⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg hv_ord_ge
    have hc_α_neg' : ((-R.i_ω) * R.τ_inv⁻¹).coeff (-1) = -((-m : ℤ) : κ) := by
      rw [neg_mul, HahnSeries.coeff_neg, hc_α_eq]
    rw [hc_α_neg'] at hcv_lhs
    rw [hc_α_eq] at hcu_lhs
    have hFu_0 : F_u.coeff (u.order + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by dsimp [k] at hk_eq ⊢; omega)) hFu_ge)
    have hFv_0 : F_v.coeff (v.order + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by dsimp [k] at hk_eq ⊢; omega)) hFv_ge)
    have hself_u : (-2 * (R.rM a b) ^ 3 * u).coeff (u.order + 2 * k - 2) =
        -2 * (R.uLeadZero s a b) ^ 3 * u.coeff u.order := by
      have hidx : u.order + 2 * k - 2 = -3 * s + u.order := by dsimp [k] at hk_eq ⊢; omega
      have h2e : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
            map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      rw [hidx, mul_assoc, h2e, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          coeff_mul_at_sum_orderTop hrab3.1 hu_ord_ge, hrab3.2]
      ring
    have hself_v : (-2 * (R.rM a b) ^ 3 * v).coeff (v.order + 2 * k - 2) =
        -2 * (R.uLeadZero s a b) ^ 3 * v.coeff v.order := by
      have hidx : v.order + 2 * k - 2 = -3 * s + v.order := by dsimp [k] at hk_eq ⊢; omega
      have h2e : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
            map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      rw [hidx, mul_assoc, h2e, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          coeff_mul_at_sum_orderTop hrab3.1 hv_ord_ge, hrab3.2]
      ring
    rw [hDu_eq, HahnSeries.coeff_add, hFu_0, add_zero, hself_u] at hcu_lhs
    rw [hDv_eq, HahnSeries.coeff_add, hFv_0, add_zero, hself_v] at hcv_lhs
    have hmu_eq : T_inv ^ 2 * ((u.order : κ) + ((-m : ℤ) : κ)) *
        (((u.order + k - 1 : ℤ) : κ) + ((-m : ℤ) : κ)) = -2 * (R.uLeadZero s a b) ^ 3 :=
      mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr hu_ne) hcu_lhs.symm
    have hmv_eq : T_inv ^ 2 * ((v.order : κ) + -((-m : ℤ) : κ)) *
        (((v.order + k - 1 : ℤ) : κ) + -((-m : ℤ) : κ)) = -2 * (R.uLeadZero s a b) ^ 3 :=
      mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr hv_ne) hcv_lhs.symm
    have hdiff_z : ((((u.order - m) - (v.order + m)) *
        ((u.order - m) + (v.order + m) + k - 1) : ℤ) : κ) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hT_ne)
      rw [mul_zero]; push_cast at hmu_eq hmv_eq ⊢
      linear_combination hmu_eq - hmv_eq
    have hprod_int : ((u.order - m) - (v.order + m)) *
        ((u.order - m) + (v.order + m) + k - 1) = 0 := Int.cast_eq_zero.mp hdiff_z
    have hsum_ne : (u.order - m) + (v.order + m) + k - 1 ≠ 0 := by
      dsimp [k] at hk_eq ⊢; omega
    have he_eq : u.order - m = v.order + m := by
      rcases mul_eq_zero.mp hprod_int with h1 | h2
      · omega
      · exact absurd h2 hsum_ne
    have hu_gt : -n < u.order := by omega
    have hv_gt : -n < v.order := by omega
    refine ⟨HahnSeries.coeff_eq_zero_of_lt_orderTop ?_,
            HahnSeries.coeff_eq_zero_of_lt_orderTop ?_⟩
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne]; exact WithTop.coe_lt_coe.mpr hu_gt
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hv_ne]; exact WithTop.coe_lt_coe.mpr hv_gt
  obtain ⟨hu1_z, hv1_z⟩ := hbin_order 0 1 2 3 (by decide)
    (by rw [hR_dM]; exact hz0) (Or.inl ⟨by simp, by simp, rfl, rfl⟩)
  obtain ⟨hu2_z, hv2_z⟩ := hbin_order 2 3 0 1 (by decide)
    (by rw [hR_dM]; exact hz5) (Or.inr ⟨by simp, by simp, rfl, rfl⟩)
  rcases hrel_nz with h | h | h | h
  · exact h hu1_z
  · exact h hv1_z
  · exact h hu2_z
  · exact h hv2_z

/-- Exclude ANY 4-maximal-pole configuration with max zero order `s ≥ 1` (`0 sorry`). -/
theorem exclude_four_max_poles
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hpole_cnt : maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = -n)) = 4)
    (hzero_cnt : 2 ≤ maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s))) :
    False := by
  let zmask : Fin 6 → Bool := fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s)
  obtain ⟨σ, hσ_adj | hσ_compl⟩ := exists_perm_of_maskCount_eq_four hpole_cnt
  · let C' := C.perm σ
    have hmin' : ∀ a b : Fin 4, a ≠ b → -n ≤ (C'.dM a b).order :=
      fun a b hab => hmin (σ a) (σ b) (σ.injective.ne hab)
    have hmax' : ∀ a b : Fin 4, a ≠ b → (C'.dM a b).order ≤ s :=
      fun a b hab => hmax (σ a) (σ b) (σ.injective.ne hab)
    have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) = decide (e ≠ 0 ∧ e ≠ 1) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_adj e)
    have hp2 : (C'.dM 0 3).order = -n := of_decide_eq_true (hp' 2)
    have hp3 : (C'.dM 1 2).order = -n := of_decide_eq_true (hp' 3)
    have hp4 : (C'.dM 1 3).order = -n := of_decide_eq_true (hp' 4)
    have hp5 : (C'.dM 2 3).order = -n := of_decide_eq_true (hp' 5)
    have hz_cnt' : 2 ≤ maskCount (fun e =>
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) := by
      have heq : (fun e => decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) =
          permEdgeMask σ zmask := funext (C.perm_order_mask_eq σ s)
      rw [heq, maskCount_permEdgeMask]; exact hzero_cnt
    have hnot_s : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 →
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s) = false := by
      intro e he0 he1
      have hp_e : (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n :=
        of_decide_eq_true ((hp' e).trans (decide_eq_true ⟨he0, he1⟩))
      exact decide_eq_false (by omega)
    dsimp [maskCount] at hz_cnt'
    rw [Finset.card_filter, Fin.sum_univ_six] at hz_cnt'
    simp only [hnot_s 2 (by decide) (by decide), hnot_s 3 (by decide) (by decide),
      hnot_s 4 (by decide) (by decide), hnot_s 5 (by decide) (by decide)] at hz_cnt'
    have hz0 : (C'.dM 0 1).order = s := by
      by_contra h0
      have hf : decide ((C'.dM (sqDistPair 0).1 (sqDistPair 0).2).order = s) = false :=
        decide_eq_false h0
      simp only [hf] at hz_cnt'
      split_ifs at hz_cnt' <;> omega
    have hz1 : (C'.dM 0 2).order = s := by
      by_contra h1
      have hf : decide ((C'.dM (sqDistPair 1).1 (sqDistPair 1).2).order = s) = false :=
        decide_eq_false h1
      simp only [hf] at hz_cnt'
      split_ifs at hz_cnt' <;> omega
    exact C'.exclude_four_max_poles_adj hn hs hmin' hmax' hz0 hz1 hp2 hp3 hp4 hp5
  · let C' := C.perm σ
    have hmin' : ∀ a b : Fin 4, a ≠ b → -n ≤ (C'.dM a b).order :=
      fun a b hab => hmin (σ a) (σ b) (σ.injective.ne hab)
    have hmax' : ∀ a b : Fin 4, a ≠ b → (C'.dM a b).order ≤ s :=
      fun a b hab => hmax (σ a) (σ b) (σ.injective.ne hab)
    have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) = decide (e ≠ 0 ∧ e ≠ 5) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_compl e)
    have hp1 : (C'.dM 0 2).order = -n := of_decide_eq_true (hp' 1)
    have hp2 : (C'.dM 0 3).order = -n := of_decide_eq_true (hp' 2)
    have hp3 : (C'.dM 1 2).order = -n := of_decide_eq_true (hp' 3)
    have hp4 : (C'.dM 1 3).order = -n := of_decide_eq_true (hp' 4)
    have hz_cnt' : 2 ≤ maskCount (fun e =>
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) := by
      have heq : (fun e => decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) =
          permEdgeMask σ zmask := funext (C.perm_order_mask_eq σ s)
      rw [heq, maskCount_permEdgeMask]; exact hzero_cnt
    have hnot_s : ∀ e : Fin 6, e ≠ 0 → e ≠ 5 →
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s) = false := by
      intro e he0 he5
      have hp_e : (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n :=
        of_decide_eq_true ((hp' e).trans (decide_eq_true ⟨he0, he5⟩))
      exact decide_eq_false (by omega)
    dsimp [maskCount] at hz_cnt'
    rw [Finset.card_filter, Fin.sum_univ_six] at hz_cnt'
    simp only [hnot_s 1 (by decide) (by decide), hnot_s 2 (by decide) (by decide),
      hnot_s 3 (by decide) (by decide), hnot_s 4 (by decide) (by decide)] at hz_cnt'
    have hz0 : (C'.dM 0 1).order = s := by
      by_contra h0
      have hf : decide ((C'.dM (sqDistPair 0).1 (sqDistPair 0).2).order = s) = false :=
        decide_eq_false h0
      simp only [hf] at hz_cnt'
      split_ifs at hz_cnt' <;> omega
    have hz5 : (C'.dM 2 3).order = s := by
      by_contra h5
      have hf : decide ((C'.dM (sqDistPair 5).1 (sqDistPair 5).2).order = s) = false :=
        decide_eq_false h5
      simp only [hf] at hz_cnt'
      split_ifs at hz_cnt' <;> omega
    exact C'.exclude_four_max_poles_compl hn hs hmin' hmax' hz0 hz5 hp1 hp2 hp3 hp4


/-! ## 5. Exclusion of Three Maximal Poles (Star) & Main Section 8.2 Theorem (`0 sorry`) -/

set_option maxHeartbeats 2400000 in
/-- Exclude 3 maximal poles forming the star `{2, 4, 5}` (`(0,3), (1,3), (2,3)` have order `-n`,
while `(0,1), (0,2), (1,2)` have order `> -n`) with max zero order `s ≥ 1` (`0 sorry`). -/
theorem exclude_three_max_poles_star
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hnon0 : -n < (C.dM 0 1).order) (hnon1 : -n < (C.dM 0 2).order) (hnon3 : -n < (C.dM 1 2).order)
    (hp2 : (C.dM 0 3).order = -n) (hp4 : (C.dM 1 3).order = -n) (hp5 : (C.dM 2 3).order = -n)
    (hzero_cnt : 2 ≤ maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s))) :
    False := by
  -- Step 1: Reorient along `(0, 3)` and `conjSwap` if needed so `M = (w, w, w, -3w)` (`w ≠ 0`)
  -- and `P = (P 0, P 1, P 2, 0)` with `P 0, P 1, P 2 ≠ 0` and `P 0 + P 1 + P 2 = 0`:
  have hne03 : (0 : Fin 4) ≠ 3 := by decide
  let R0 := C.reorient hne03
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne03 hn hmin hp2
  obtain ⟨_, _, _, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hPM0
  have hZ_tri0 : ∀ {i j : Fin 4}, i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      j ∈ ({0, 1, 2} : Finset (Fin 4)) → i ≠ j →
      ((R0.qP j).coeff (-n) - (R0.qP i).coeff (-n)) *
        ((R0.qM j).coeff (-n) - (R0.qM i).coeff (-n)) = 0 := by
    intro i j hi hj hij
    rw [hPM0 i j]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM i j).orderTop + (C.dM i j).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hij), ← WithTop.coe_add]
    have hgt : -n < (C.dM i j).order := by
      fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
        simp only [fin4_mk0, fin4_mk1, fin4_mk2]
      · exact hnon0
      · exact hnon1
      · rw [C.hd_comm 1 0]; exact hnon0
      · exact hnon3
      · rw [C.hd_comm 2 0]; exact hnon1
      · rw [C.hd_comm 2 1]; exact hnon3
    exact WithTop.coe_lt_coe.mpr (by omega)
  have hM_or_P_const : ((R0.qM 0).coeff (-n) = (R0.qM 1).coeff (-n) ∧
                        (R0.qM 1).coeff (-n) = (R0.qM 2).coeff (-n)) ∨
                       ((R0.qP 0).coeff (-n) = (R0.qP 1).coeff (-n) ∧
                        (R0.qP 1).coeff (-n) = (R0.qP 2).coeff (-n)) := by
    by_cases hP_all : (R0.qP 0).coeff (-n) = (R0.qP 1).coeff (-n) ∧
        (R0.qP 1).coeff (-n) = (R0.qP 2).coeff (-n)
    · exact Or.inr hP_all
    · refine Or.inl ?_
      by_cases hp01 : (R0.qP 0).coeff (-n) ≠ (R0.qP 1).coeff (-n)
      · have hm01 : (R0.qM 0).coeff (-n) = (R0.qM 1).coeff (-n) :=
          (sub_eq_zero.mp ((mul_eq_zero.mp (hZ_tri0 (by simp) (by simp) (by decide))).resolve_left
            (sub_ne_zero.mpr hp01.symm))).symm
        by_cases hp20 : (R0.qP 2).coeff (-n) ≠ (R0.qP 0).coeff (-n)
        · have hm02 : (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n) :=
            sub_eq_zero.mp ((mul_eq_zero.mp (hZ_tri0 (by simp) (by simp) (by decide))).resolve_left
              (sub_ne_zero.mpr hp20))
          exact ⟨hm01, hm01.symm.trans hm02.symm⟩
        · push Not at hp20
          have hp21 : (R0.qP 2).coeff (-n) ≠ (R0.qP 1).coeff (-n) := by rwa [hp20]
          have hm12 : (R0.qM 2).coeff (-n) = (R0.qM 1).coeff (-n) :=
            sub_eq_zero.mp ((mul_eq_zero.mp (hZ_tri0 (by simp) (by simp) (by decide))).resolve_left
              (sub_ne_zero.mpr hp21))
          exact ⟨hm01, hm12.symm⟩
      · push Not at hp01
        have hp12 : (R0.qP 1).coeff (-n) ≠ (R0.qP 2).coeff (-n) := fun h => hP_all ⟨hp01, h⟩
        have hm12 : (R0.qM 1).coeff (-n) = (R0.qM 2).coeff (-n) :=
          (sub_eq_zero.mp ((mul_eq_zero.mp (hZ_tri0 (by simp) (by simp) (by decide))).resolve_left
            (sub_ne_zero.mpr hp12.symm))).symm
        have hp02 : (R0.qP 2).coeff (-n) ≠ (R0.qP 0).coeff (-n) := by rw [hp01]; exact hp12.symm
        have hm02 : (R0.qM 0).coeff (-n) = (R0.qM 2).coeff (-n) :=
          (sub_eq_zero.mp ((mul_eq_zero.mp (hZ_tri0 (by simp) (by simp) (by decide))).resolve_left
            (sub_ne_zero.mpr hp02))).symm
        exact ⟨hm02.trans hm12.symm, hm12⟩
  let R : CovariantCircularArc κ :=
    if (R0.qM 0).coeff (-n) = (R0.qM 1).coeff (-n) ∧
       (R0.qM 1).coeff (-n) = (R0.qM 2).coeff (-n) then R0 else R0.conjSwap
  have hR_dM : R.dM = C.dM := by dsimp [R]; split_ifs <;> rfl
  have hR_rM : R.rM = C.rM := by dsimp [R]; split_ifs <;> rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  have hM_tri : (R.qM 0).coeff (-n) = (R.qM 1).coeff (-n) ∧
      (R.qM 1).coeff (-n) = (R.qM 2).coeff (-n) := by
    dsimp [R]
    split_ifs with h
    · exact h
    · exact hM_or_P_const.resolve_left h
  obtain ⟨hsumP, hsumM, _, hPM, hZ_sum, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hPM hZ_sum
  let w : κ := (R.qM 0).coeff (-n)
  have hM0_w : (R.qM 0).coeff (-n) = w := rfl
  have hM1_w : (R.qM 1).coeff (-n) = w := hM_tri.1.symm
  have hM2_w : (R.qM 2).coeff (-n) = w := (hM_tri.1.trans hM_tri.2).symm
  rw [Fin.sum_univ_four] at hsumP hsumM
  have hM3_w : (R.qM 3).coeff (-n) = -3 * w := by
    rw [hM0_w, hM1_w, hM2_w] at hsumM; linear_combination hsumM
  have hZstar_ne : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), ((R.dM i 3) ^ 2).coeff (-2 * n) ≠ 0 := by
    intro i hi
    rw [hR_dM]
    have hi3 : i ≠ 3 := by fin_cases i <;> simp at hi <;> decide
    have hpi : (C.dM i 3).order = -n := by
      fin_cases i <;> simp at hi <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2]
      · exact hp2
      · exact hp4
      · exact hp5
    have hge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM i 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hi3), hpi]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hge hge]
    have hc : (C.dM i 3).coeff (-n) ≠ 0 := by
      rw [← hpi]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hi3)
    exact mul_ne_zero hc hc
  have hw_ne : w ≠ 0 := fun h0 => by
    apply hZstar_ne 0 (by simp)
    rw [← hPM 0 3, hM0_w, hM3_w, h0]; ring
  have hZ_tri_zero : ((R.dM 0 1) ^ 2).coeff (-2 * n) = 0 ∧
      ((R.dM 0 2) ^ 2).coeff (-2 * n) = 0 ∧ ((R.dM 1 2) ^ 2).coeff (-2 * n) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hPM 0 1, hM0_w, hM1_w, sub_self, mul_zero]
    · rw [← hPM 0 2, hM0_w, hM2_w, sub_self, mul_zero]
    · rw [← hPM 1 2, hM1_w, hM2_w, sub_self, mul_zero]
  have hP3_0 : (R.qP 3).coeff (-n) = 0 := by
    rw [Fin.sum_univ_six] at hZ_sum
    dsimp [sqDistPair, Matrix.cons_val] at hZ_sum
    rw [hZ_tri_zero.1, hZ_tri_zero.2.1, hZ_tri_zero.2.2,
        ← hPM 0 3, ← hPM 1 3, ← hPM 2 3, hM0_w, hM1_w, hM2_w, hM3_w] at hZ_sum
    have h16w : (-16 : κ) * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    apply mul_left_cancel₀ h16w
    rw [mul_zero]
    linear_combination hZ_sum - 4 * w * hsumP
  have hP_tri_sum : (R.qP 0).coeff (-n) + (R.qP 1).coeff (-n) + (R.qP 2).coeff (-n) = 0 := by
    rw [hP3_0, add_zero] at hsumP; exact hsumP
  have hP_tri_nz : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), (R.qP i).coeff (-n) ≠ 0 := by
    intro i hi h0
    apply hZstar_ne i hi
    rw [← hPM i 3, hP3_0, h0, sub_self, zero_mul]
  -- Step 2: Weak force on `R.qM 3` gives `-1 ≤ (R.i_ω * R.τ_inv⁻¹).orderTop`:
  have hF3_weak : (((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 3))).orderTop) ∧
    (((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).orderTop) := by
    have hr3j : ∀ j ∈ Finset.univ.erase (3 : Fin 4),
        (((3 * n : ℤ) : WithTop ℤ)) ≤ ((R.rM 3 j) ^ 3).orderTop := by
      intro j hj
      have hj3 : j ≠ 3 := Finset.ne_of_mem_erase hj
      have hr_n : (R.rM 3 j).order = n := by
        rw [hR_rM, (C.order_rM hj3.symm).1, C.hd_comm 3 j]
        fin_cases j <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3] at *
        · rw [hp2]; ring
        · rw [hp4]; ring
        · rw [hp5]; ring
        · exact absurd rfl hj3
      have hr_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 3 j).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hj3.symm), hr_n]
      rw [show (R.rM 3 j) ^ 3 = R.rM 3 j * R.rM 3 j * R.rM 3 j by ring,
          show (3 * n : ℤ) = (n + n) + n by omega]
      exact orderTop_mul_ge (orderTop_mul_ge hr_ge hr_ge) hr_ge
    refine ⟨?_, ?_⟩
    · rw [R.Dp_sq_qP 3]
      refine orderTop_sum_ge _ _ (2 * n) fun j hj => ?_
      rw [show (2 * n : ℤ) = 3 * n + -n by omega]
      exact orderTop_mul_ge (hr3j j hj) (orderTop_sub_ge (hPR j) (hPR 3))
    · rw [R.Dm_sq_qM 3]
      refine orderTop_sum_ge _ _ (2 * n) fun j hj => ?_
      rw [show (2 * n : ℤ) = 3 * n + -n by omega]
      exact orderTop_mul_ge (hr3j j hj) (orderTop_sub_ge (hMR j) (hMR 3))
  obtain ⟨hqM3_ne, hqM3_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨hMR 3, by rw [hM3_w]; exact mul_ne_zero (by norm_num) hw_ne⟩
  obtain ⟨_, hα⟩ := R.sundman_angular_bound_of_weak_coord hn (by omega : (0 : ℤ) ≤ n) le_rfl
    hPR hMR hqM3_ne hqM3_ord (Or.inr rfl) hF3_weak.2
  -- Step 3: Prove ALL THREE internal edges `(0,1), (0,2), (1,2)` have order `s` AND `P 0, P 1, P 2`
  -- are pairwise distinct (`saari_equal_mass.tex:4985–5000`):
  have hmaxR : ∀ a b : Fin 4, a ≠ b → (R.dM a b).order ≤ s := by rw [hR_dM]; exact hmax
  have hu03 : R.uLeadZero s 0 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu13 : R.uLeadZero s 1 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu23 : R.uLeadZero s 2 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu_sum : R.uLeadZero s 0 1 + R.uLeadZero s 0 2 + R.uLeadZero s 1 2 = 0 := by
    have h := R.sum_uLeadZero_eq_zero hs; rw [hu03, hu13, hu23] at h; linear_combination h
  -- At least two of `{u01, u02, u12}` are nonzero:
  have hnot_all0 : ¬(R.uLeadZero s 0 1 = 0 ∧ R.uLeadZero s 0 2 = 0 ∧ R.uLeadZero s 1 2 = 0) := by
    rintro ⟨h01, h02, h12⟩
    have hempty : (Finset.univ.filter
        fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro he
      have hne_u : R.uLeadZero s (sqDistPair e).1 (sqDistPair e).2 ≠ 0 :=
        (R.uLeadZero_ne_zero_iff hmaxR (sqDistPair_fst_ne_snd e)).mpr (by rwa [hR_dM])
      fin_cases e <;> dsimp [sqDistPair, Matrix.cons_val] at hne_u
      · exact hne_u h01
      · exact hne_u h02
      · exact hne_u hu03
      · exact hne_u h12
      · exact hne_u hu13
      · exact hne_u hu23
    dsimp [maskCount] at hzero_cnt
    simp only [decide_eq_true_iff] at hzero_cnt
    rw [hempty, Finset.card_empty] at hzero_cnt
    omega
  have hsmallM_of_Pne : ∀ {a b : Fin 4} (hab : a ≠ b),
      (R.dM a b).order = s → (R.qP b).coeff (-n) ≠ (R.qP a).coeff (-n) →
      (((2 * s + n : ℤ) : WithTop ℤ)) ≤ (R.qM b - R.qM a).orderTop := by
    intro a b hab ho hp_ne
    have hZ_ge : (((2 * s : ℤ) : WithTop ℤ)) ≤ ((R.dM a b) ^ 2).orderTop := by
      rw [sq, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hab),
          ho, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
    obtain ⟨hne_p, hord_p⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨orderTop_sub_ge (hPR b) (hPR a), by rw [HahnSeries.coeff_sub]; exact sub_ne_zero.mpr hp_ne⟩
    have h := (orderTop_and_coeff_of_mul_eq hne_p hord_p hZ_ge (R.hd_sq a b).symm).1
    rwa [show (2 * s - -n : ℤ) = 2 * s + n by omega] at h
  -- Symmetric helper excluding `u_s j l = 0` for any permutation `(i, j, l)` of `(0, 1, 2)`:
  have hno_two_only : ∀ (i j l : Fin 4),
      i ∈ ({0, 1, 2} : Finset (Fin 4)) → j ∈ ({0, 1, 2} : Finset (Fin 4)) →
      l ∈ ({0, 1, 2} : Finset (Fin 4)) →
      i ≠ j → i ≠ l → j ≠ l →
      (R.qP i).coeff (-n) + (R.qP j).coeff (-n) + (R.qP l).coeff (-n) = 0 →
      R.uLeadZero s j l = 0 → R.uLeadZero s i j ≠ 0 → R.uLeadZero s i l ≠ 0 → False := by
    intro i j l hi hj hl hij hil hjl hP_ijl hujl0 huij huil
    have ho_ij : (R.dM i j).order = s := (R.uLeadZero_ne_zero_iff hmaxR hij).mp huij
    have ho_il : (R.dM i l).order = s := (R.uLeadZero_ne_zero_iff hmaxR hil).mp huil
    have hlt_jl : (R.dM j l).order < s :=
      lt_of_le_of_ne (hmaxR j l hjl) fun heq =>
        ((R.uLeadZero_ne_zero_iff hmaxR hjl).mpr heq) hujl0
    by_cases hPji : (R.qP j).coeff (-n) = (R.qP i).coeff (-n)
    · by_cases hPli : (R.qP l).coeff (-n) = (R.qP i).coeff (-n)
      · rw [hPji, hPli] at hP_ijl
        exact hP_tri_nz i hi ((mul_eq_zero.mp (show (3 : κ) * (R.qP i).coeff (-n) = 0 by
          linear_combination hP_ijl)).resolve_left (by norm_num))
      · have hFPl_eq : (∑ m : Fin 4, (R.uLeadZero s l m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP l).coeff (-n))) =
            (R.uLeadZero s i l) ^ 3 * ((R.qP i).coeff (-n) - (R.qP l).coeff (-n)) := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;>
            try (exfalso; revert hi hj hl hij hil hjl; decide)
          all_goals
            dsimp only at *
            simp only [fin4_mk0, fin4_mk1, fin4_mk2] at *
            rw [Fin.sum_univ_four, R.uLeadZero_diag s]
            try rw [R.uLeadZero_comm s 1 0]
            try rw [R.uLeadZero_comm s 2 0]
            try rw [R.uLeadZero_comm s 2 1]
            try rw [R.uLeadZero_comm s 1 0] at hujl0
            try rw [R.uLeadZero_comm s 2 0] at hujl0
            try rw [R.uLeadZero_comm s 2 1] at hujl0
            simp only [hu03, hu13, hu23, hujl0]
            ring
        have hFPj_eq : (∑ m : Fin 4, (R.uLeadZero s j m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP j).coeff (-n))) = 0 := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;>
            try (exfalso; revert hi hj hl hij hil hjl; decide)
          all_goals
            dsimp only at *
            simp only [fin4_mk0, fin4_mk1, fin4_mk2] at *
            rw [Fin.sum_univ_four, R.uLeadZero_diag s]
            try rw [R.uLeadZero_comm s 1 0]
            try rw [R.uLeadZero_comm s 2 0]
            try rw [R.uLeadZero_comm s 2 1]
            try rw [R.uLeadZero_comm s 1 0] at hujl0
            try rw [R.uLeadZero_comm s 2 0] at hujl0
            try rw [R.uLeadZero_comm s 2 1] at hujl0
            simp only [hu03, hu13, hu23, hujl0, hPji]
            ring
        have hFPl_nz : (∑ m : Fin 4, (R.uLeadZero s l m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP l).coeff (-n))) ≠ 0 := by
          rw [hFPl_eq]
          exact mul_ne_zero (pow_ne_zero 3 huil) (sub_ne_zero.mpr (Ne.symm hPli))
        obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
          ⟨i, hP_tri_nz i hi⟩ ⟨0, hw_ne⟩ hα
        obtain ⟨_, _, hbalP, _⟩ := hbal ⟨l, Or.inl hFPl_nz⟩
        have hj_eq := hbalP j; rw [hFPj_eq] at hj_eq
        have hμP0 := (mul_eq_zero.mp hj_eq).resolve_right (hP_tri_nz j hj)
        have hl_eq := hbalP l; rw [hμP0, zero_mul] at hl_eq
        exact hFPl_nz hl_eq.symm
    · by_cases hPli : (R.qP l).coeff (-n) = (R.qP i).coeff (-n)
      · have hFPj_eq : (∑ m : Fin 4, (R.uLeadZero s j m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP j).coeff (-n))) =
            (R.uLeadZero s i j) ^ 3 * ((R.qP i).coeff (-n) - (R.qP j).coeff (-n)) := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;>
            try (exfalso; revert hi hj hl hij hil hjl; decide)
          all_goals
            dsimp only at *
            simp only [fin4_mk0, fin4_mk1, fin4_mk2] at *
            rw [Fin.sum_univ_four, R.uLeadZero_diag s]
            try rw [R.uLeadZero_comm s 1 0]
            try rw [R.uLeadZero_comm s 2 0]
            try rw [R.uLeadZero_comm s 2 1]
            try rw [R.uLeadZero_comm s 1 0] at hujl0
            try rw [R.uLeadZero_comm s 2 0] at hujl0
            try rw [R.uLeadZero_comm s 2 1] at hujl0
            simp only [hu03, hu13, hu23, hujl0]
            ring
        have hFPl_eq : (∑ m : Fin 4, (R.uLeadZero s l m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP l).coeff (-n))) = 0 := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;>
            try (exfalso; revert hi hj hl hij hil hjl; decide)
          all_goals
            dsimp only at *
            simp only [fin4_mk0, fin4_mk1, fin4_mk2] at *
            rw [Fin.sum_univ_four, R.uLeadZero_diag s]
            try rw [R.uLeadZero_comm s 1 0]
            try rw [R.uLeadZero_comm s 2 0]
            try rw [R.uLeadZero_comm s 2 1]
            try rw [R.uLeadZero_comm s 1 0] at hujl0
            try rw [R.uLeadZero_comm s 2 0] at hujl0
            try rw [R.uLeadZero_comm s 2 1] at hujl0
            simp only [hu03, hu13, hu23, hujl0, hPli]
            ring
        have hFPj_nz : (∑ m : Fin 4, (R.uLeadZero s j m) ^ 3 *
            ((R.qP m).coeff (-n) - (R.qP j).coeff (-n))) ≠ 0 := by
          rw [hFPj_eq]
          exact mul_ne_zero (pow_ne_zero 3 huij) (sub_ne_zero.mpr (Ne.symm hPji))
        obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
          ⟨i, hP_tri_nz i hi⟩ ⟨0, hw_ne⟩ hα
        obtain ⟨_, _, hbalP, _⟩ := hbal ⟨j, Or.inl hFPj_nz⟩
        have hl_eq := hbalP l; rw [hFPl_eq] at hl_eq
        have hμP0 := (mul_eq_zero.mp hl_eq).resolve_right (hP_tri_nz l hl)
        have hj_eq := hbalP j; rw [hμP0, zero_mul] at hj_eq
        exact hFPj_nz hj_eq.symm
      · have hMji := hsmallM_of_Pne hij ho_ij hPji
        have hMli := hsmallM_of_Pne hil ho_il hPli
        have hMlj : (((2 * s + n : ℤ) : WithTop ℤ)) ≤ (R.qM l - R.qM j).orderTop := by
          rw [show R.qM l - R.qM j = (R.qM l - R.qM i) - (R.qM j - R.qM i) by ring]
          exact orderTop_sub_ge hMli hMji
        have hZjl_ge : (((2 * s : ℤ) : WithTop ℤ)) ≤ ((R.dM j l) ^ 2).orderTop := by
          rw [R.hd_sq j l, show (2 * s : ℤ) = -n + (2 * s + n) by omega]
          exact orderTop_mul_ge (orderTop_sub_ge (hPR l) (hPR j)) hMlj
        rw [sq, HahnSeries.orderTop_mul,
            ← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hjl),
            ← WithTop.coe_add, WithTop.coe_le_coe] at hZjl_ge
        omega
  have hu01_nz : R.uLeadZero s 0 1 ≠ 0 := by
    intro h0
    have h02 : R.uLeadZero s 0 2 ≠ 0 := fun h02 => hnot_all0 ⟨h0, h02, by
      rw [h0, h02] at hu_sum; linear_combination hu_sum⟩
    have h12 : R.uLeadZero s 1 2 ≠ 0 := fun h12 => hnot_all0 ⟨h0, by
      rw [h0, h12] at hu_sum; linear_combination hu_sum, h12⟩
    exact hno_two_only 2 0 1 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by linear_combination hP_tri_sum) h0
      (by rw [R.uLeadZero_comm s]; exact h02) (by rw [R.uLeadZero_comm s]; exact h12)
  have hu02_nz : R.uLeadZero s 0 2 ≠ 0 := by
    intro h0
    have h12 : R.uLeadZero s 1 2 ≠ 0 := fun h12 => hu01_nz (by
      rw [h0, h12] at hu_sum; linear_combination hu_sum)
    exact hno_two_only 1 0 2 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      (by linear_combination hP_tri_sum) h0
      (by rw [R.uLeadZero_comm s]; exact hu01_nz) h12
  have hu12_nz : R.uLeadZero s 1 2 ≠ 0 := by
    intro h0
    exact hno_two_only 0 1 2 (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
      hP_tri_sum h0 hu01_nz hu02_nz
  have ho01 : (R.dM 0 1).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu01_nz
  have ho02 : (R.dM 0 2).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu02_nz
  have ho12 : (R.dM 1 2).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu12_nz
  -- Prove `P 0, P 1, P 2` are pairwise distinct:
  have hP_dist_helper : ∀ (i j l : Fin 4),
      i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      i ≠ j → i ≠ l → j ≠ l →
      (R.dM i j).order = s → (R.dM i l).order = s → (R.dM j l).order = s →
      (R.qP i).coeff (-n) + (R.qP j).coeff (-n) + (R.qP l).coeff (-n) = 0 →
      (R.qP j).coeff (-n) ≠ (R.qP i).coeff (-n) := by
    intro i j l hi hij hil hjl hoij hoil hojl hP_ijl hP_eq
    have hPl_ne_i : (R.qP l).coeff (-n) ≠ (R.qP i).coeff (-n) := fun hPl => by
      rw [hP_eq, hPl] at hP_ijl
      exact hP_tri_nz i hi ((mul_eq_zero.mp (show (3 : κ) * (R.qP i).coeff (-n) = 0 by
        linear_combination hP_ijl)).resolve_left (by norm_num))
    have hPl_ne_j : (R.qP l).coeff (-n) ≠ (R.qP j).coeff (-n) := by rwa [hP_eq]
    have hMli := hsmallM_of_Pne hil hoil hPl_ne_i
    have hMlj := hsmallM_of_Pne hjl hojl hPl_ne_j
    have hMji : (((2 * s + n : ℤ) : WithTop ℤ)) ≤ (R.qM j - R.qM i).orderTop := by
      rw [show R.qM j - R.qM i = (R.qM l - R.qM i) - (R.qM l - R.qM j) by ring]
      exact orderTop_sub_ge hMli hMlj
    have hPji_gt : (((-n + 1 : ℤ) : WithTop ℤ)) ≤ (R.qP j - R.qP i).orderTop :=
      succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge (hPR j) (hPR i))
        (by rw [HahnSeries.coeff_sub, hP_eq, sub_self])
    have hZij_gt : (((2 * s + 1 : ℤ) : WithTop ℤ)) ≤ ((R.dM i j) ^ 2).orderTop := by
      rw [R.hd_sq i j, show (2 * s + 1 : ℤ) = (-n + 1) + (2 * s + n) by omega]
      exact orderTop_mul_ge hPji_gt hMji
    rw [sq, HahnSeries.orderTop_mul,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hij), hoij,
        ← WithTop.coe_add, WithTop.coe_le_coe] at hZij_gt
    omega
  have hP10_ne : (R.qP 1).coeff (-n) ≠ (R.qP 0).coeff (-n) :=
    hP_dist_helper 0 1 2 (by simp) (by decide) (by decide) (by decide) ho01 ho02 ho12 hP_tri_sum
  have hP20_ne : (R.qP 2).coeff (-n) ≠ (R.qP 0).coeff (-n) :=
    hP_dist_helper 0 2 1 (by simp) (by decide) (by decide) (by decide)
      ho02 ho01 (by rw [R.hd_comm 2 1]; exact ho12) (by linear_combination hP_tri_sum)
  -- Step 4: Rotating-frame Jacobi bounds, `(R.qP 3).order = n`, `k ≤ 1`, and `c_α = -n`:
  have hM10_sm := hsmallM_of_Pne (by decide : (0 : Fin 4) ≠ 1) ho01 hP10_ne
  have hM20_sm := hsmallM_of_Pne (by decide : (0 : Fin 4) ≠ 2) ho02 hP20_ne
  let Y_P (j : Fin 4) : LaurentSeries κ := R.qP j + HahnSeries.C ((3 : κ)⁻¹) * R.qP 3
  let Y_M (j : Fin 4) : LaurentSeries κ := R.qM j + HahnSeries.C ((3 : κ)⁻¹) * R.qM 3
  have hc3 : HahnSeries.C ((3 : κ)⁻¹) * (3 : LaurentSeries κ) = 1 := by
    have h3 : (3 : LaurentSeries κ) = HahnSeries.C (3 : κ) :=
      (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3).symm
    rw [h3, ← map_mul, inv_mul_cancel₀ (by norm_num : (3 : κ) ≠ 0), map_one]
  have hYP_ge : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)), ((-n : ℤ) : WithTop ℤ) ≤ (Y_P j).orderTop := by
    intro j _
    dsimp [Y_P]
    refine orderTop_add_ge (hPR j) ?_
    have h1 := orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹)) (hPR 3)
    rwa [zero_add] at h1
  have hYM_ge : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      (((2 * s + n : ℤ) : WithTop ℤ)) ≤ (Y_M j).orderTop := by
    have hsum_YM : Y_M 0 + Y_M 1 + Y_M 2 = 0 := by
      have hsM := R.hsum_qM; rw [Fin.sum_univ_four] at hsM
      dsimp [Y_M]; linear_combination hsM + (R.qM 3) * hc3
    have hYM0 : Y_M 0 = -HahnSeries.C ((3 : κ)⁻¹) * ((R.qM 1 - R.qM 0) + (R.qM 2 - R.qM 0)) := by
      have hdiff1 : Y_M 1 - Y_M 0 = R.qM 1 - R.qM 0 := by dsimp [Y_M]; ring
      have hdiff2 : Y_M 2 - Y_M 0 = R.qM 2 - R.qM 0 := by dsimp [Y_M]; ring
      apply mul_left_cancel₀ (by norm_num : (3 : LaurentSeries κ) ≠ 0)
      linear_combination hsum_YM - hdiff1 - hdiff2 +
        ((R.qM 1 - R.qM 0) + (R.qM 2 - R.qM 0)) * hc3
    have h0_ge : (((2 * s + n : ℤ) : WithTop ℤ)) ≤ (Y_M 0).orderTop := by
      rw [hYM0, neg_mul, orderTop_neg_eq]
      have h1 := orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹)) (orderTop_add_ge hM10_sm hM20_sm)
      rwa [zero_add] at h1
    intro j hj
    fin_cases j <;> simp at hj <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2]
    · exact h0_ge
    · rw [show Y_M 1 = Y_M 0 + (R.qM 1 - R.qM 0) by dsimp [Y_M]; ring]
      exact orderTop_add_ge h0_ge hM10_sm
    · rw [show Y_M 2 = Y_M 0 + (R.qM 2 - R.qM 0) by dsimp [Y_M]; ring]
      exact orderTop_add_ge h0_ge hM20_sm
  have hc43 : HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) =
      (4 : LaurentSeries κ) * HahnSeries.C ((3 : κ)⁻¹) := by
    have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) :=
      (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 4).symm
    rw [h4, ← map_mul]
  have hJac_star : ∀ (p m : Fin 4 → LaurentSeries κ),
      p 0 + p 1 + p 2 + p 3 = 0 →
      m 0 + m 1 + m 2 + m 3 = 0 →
      p 0 * m 0 + p 1 * m 1 + p 2 * m 2 + p 3 * m 3 =
        (p 0 + HahnSeries.C ((3 : κ)⁻¹) * p 3) * (m 0 + HahnSeries.C ((3 : κ)⁻¹) * m 3) +
        (p 1 + HahnSeries.C ((3 : κ)⁻¹) * p 3) * (m 1 + HahnSeries.C ((3 : κ)⁻¹) * m 3) +
        (p 2 + HahnSeries.C ((3 : κ)⁻¹) * p 3) * (m 2 + HahnSeries.C ((3 : κ)⁻¹) * m 3) +
        HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * p 3 * m 3 := by
    intro p m hsp hsm
    rw [hc43]
    apply mul_left_cancel₀ (by norm_num : (3 : LaurentSeries κ) ≠ 0)
    linear_combination -3 * HahnSeries.C ((3 : κ)⁻¹) * (m 3 * hsp + p 3 * hsm) -
      3 * p 3 * m 3 * (HahnSeries.C ((3 : κ)⁻¹) + 1) * hc3
  have hqP3_ord_n : R.qP 3 ≠ 0 ∧ (R.qP 3).order = n := by
    have hIn := R.hinertia; have hsP := R.hsum_qP; have hsM := R.hsum_qM
    rw [Fin.sum_univ_four] at hIn hsP hsM
    rw [hJac_star R.qP R.qM hsP hsM] at hIn
    change Y_P 0 * Y_M 0 + Y_P 1 * Y_M 1 + Y_P 2 * Y_M 2 +
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * R.qP 3 * R.qM 3 = 1 at hIn
    have htri_ge : (((2 * s : ℤ) : WithTop ℤ)) ≤
        (Y_P 0 * Y_M 0 + Y_P 1 * Y_M 1 + Y_P 2 * Y_M 2).orderTop := by
      have ht : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
          (((2 * s : ℤ) : WithTop ℤ)) ≤ (Y_P j * Y_M j).orderTop := by
        intro j hj
        rw [show (2 * s : ℤ) = -n + (2 * s + n) by omega]
        exact orderTop_mul_ge (hYP_ge j hj) (hYM_ge j hj)
      exact orderTop_add_ge (orderTop_add_ge (ht 0 (by simp)) (ht 1 (by simp))) (ht 2 (by simp))
    let ext_in := HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * R.qP 3 * R.qM 3
    have hext_eq : ext_in = 1 - (Y_P 0 * Y_M 0 + Y_P 1 * Y_M 1 + Y_P 2 * Y_M 2) := by
      dsimp [ext_in]; linear_combination hIn
    have hext_ge : ((0 : ℤ) : WithTop ℤ) ≤ ext_in.orderTop := by
      rw [hext_eq]
      exact orderTop_sub_ge (by simp) (le_trans (WithTop.coe_le_coe.mpr (by omega)) htri_ge)
    have hext_c0 : ext_in.coeff 0 = 1 := by
      rw [hext_eq, HahnSeries.coeff_sub]
      have h0 : (Y_P 0 * Y_M 0 + Y_P 1 * Y_M 1 + Y_P 2 * Y_M 2).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) htri_ge)
      have h1 : (1 : LaurentSeries κ).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
      rw [h1, h0, sub_zero]
    obtain ⟨hext_ne, hext_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨hext_ge, by rw [hext_c0]; exact one_ne_zero⟩
    have hc_ne : (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) h0
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
      norm_num at hc
    have hc_ord0 : (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ).order = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.order_single (by norm_num)]
    have hqP3_ne : R.qP 3 ≠ 0 := fun h0 => hext_ne (by dsimp [ext_in]; rw [h0, mul_zero, zero_mul])
    dsimp [ext_in] at hext_ord
    rw [HahnSeries.order_mul (mul_ne_zero hc_ne hqP3_ne) hqM3_ne,
        HahnSeries.order_mul hc_ne hqP3_ne, hc_ord0, hqM3_ord] at hext_ord
    exact ⟨hqP3_ne, by omega⟩
  -- Prove `k ≤ 1` from `R.hKin`:
  let k := R.τ_inv.order
  have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ ((-R.i_ω) * R.τ_inv⁻¹).orderTop := by
    rw [neg_mul, orderTop_neg_eq]; exact hα
  have hk_le_one : k ≤ 1 := by
    by_contra hk_gt
    push Not at hk_gt
    have hsvP : R.vP 0 + R.vP 1 + R.vP 2 + R.vP 3 = 0 := by
      simp only [R.hvP_eq]
      rw [← covDeriv_add, ← covDeriv_add, ← covDeriv_add]
      have hsP := R.hsum_qP; rw [Fin.sum_univ_four] at hsP
      rw [hsP]; dsimp [covDeriv]; simp
    have hsvM : R.vM 0 + R.vM 1 + R.vM 2 + R.vM 3 = 0 := by
      simp only [R.hvM_eq]
      rw [← covDeriv_add, ← covDeriv_add, ← covDeriv_add]
      have hsM := R.hsum_qM; rw [Fin.sum_univ_four] at hsM
      rw [hsM]; dsimp [covDeriv]; simp
    have hKin := R.hKin; rw [Fin.sum_univ_four] at hKin
    rw [hJac_star R.vP R.vM hsvP hsvM] at hKin
    have hVp_eq : ∀ j : Fin 4,
        R.vP j + HahnSeries.C ((3 : κ)⁻¹) * R.vP 3 = covDeriv R.τ_inv R.i_ω (Y_P j) := by
      intro j; dsimp [Y_P]; rw [R.hvP_eq j, R.hvP_eq 3, covDeriv_add, covDeriv_C_mul]
    have hVm_eq : ∀ j : Fin 4,
        R.vM j + HahnSeries.C ((3 : κ)⁻¹) * R.vM 3 = covDeriv R.τ_inv (-R.i_ω) (Y_M j) := by
      intro j; dsimp [Y_M]; rw [R.hvM_eq j, R.hvM_eq 3, covDeriv_add, covDeriv_C_mul]
    rw [hVp_eq 0, hVp_eq 1, hVp_eq 2, hVm_eq 0, hVm_eq 1, hVm_eq 2] at hKin
    have htri_k : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        ((1 : WithTop ℤ)) ≤
          (covDeriv R.τ_inv R.i_ω (Y_P j) * covDeriv R.τ_inv (-R.i_ω) (Y_M j)).orderTop := by
      intro j hj
      have h1 := (coeff_covDeriv_of_ge_neg_one R.hτ_ne hα (hYP_ge j hj)).1
      have h2 := (coeff_covDeriv_of_ge_neg_one R.hτ_ne hα_neg (hYM_ge j hj)).1
      exact le_trans (WithTop.coe_le_coe.mpr (by dsimp [k] at hk_gt; omega))
        (orderTop_mul_ge h1 h2)
    have hext_k : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * R.vP 3 * R.vM 3).orderTop := by
      have hqP3_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.qP 3).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hqP3_ord_n.1, hqP3_ord_n.2]
      have hqM3_ge : ((-n : ℤ) : WithTop ℤ) ≤ (R.qM 3).orderTop := hMR 3
      rw [R.hvP_eq 3, R.hvM_eq 3]
      have h1 := (coeff_covDeriv_of_ge_neg_one R.hτ_ne hα hqP3_ge).1
      have h2 := (coeff_covDeriv_of_ge_neg_one R.hτ_ne hα_neg hqM3_ge).1
      exact le_trans (WithTop.coe_le_coe.mpr (by dsimp [k] at hk_gt; omega))
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹)) h1) h2)
    have hKin_ge1 : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C (algebraMap ℂ κ (R.U0 : ℂ)) : LaurentSeries κ).orderTop := by
      rw [← hKin]
      exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge
        (htri_k 0 (by simp)) (htri_k 1 (by simp))) (htri_k 2 (by simp))) hext_k
    have hU0_z : algebraMap ℂ κ (R.U0 : ℂ) = 0 := by
      have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hKin_ge1)
      rwa [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc
    have hU0_r : R.U0 = 0 :=
      Complex.ofReal_eq_zero.mp
        ((map_eq_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mp hU0_z)
    have h54 := R.hU0_sq; rw [hU0_r] at h54; norm_num at h54
  -- Prove `c_α = (-n : κ)` using `k ≤ 1` and weak forces on `qP 3` (`order = n`) and `qM 3` (`order = -n`):
  let c_α := (R.i_ω * R.τ_inv⁻¹).coeff (-1)
  let T_inv := R.τ_inv.coeff k
  have hT_ne : T_inv ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr R.hτ_ne
  have hc_α_eq : c_α = (-n : κ) := by
    have hqP3_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.qP 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hqP3_ord_n.1, hqP3_ord_n.2]
    obtain ⟨_, haccP⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα hqP3_ge
    obtain ⟨_, haccM⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg (hMR 3)
    rw [show ((-R.i_ω) * R.τ_inv⁻¹).coeff (-1) = -c_α by rw [neg_mul, HahnSeries.coeff_neg]]
      at haccM
    have h0P : (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 3))).coeff
        (n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hF3_weak.1)
    have h0M : (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff
        (-n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hF3_weak.2)
    rw [h0P] at haccP; rw [h0M, ← sub_eq_add_neg, ← sub_eq_add_neg] at haccM
    have hcP_ne : (R.qP 3).coeff n ≠ 0 := by
      rw [← hqP3_ord_n.2]; exact HahnSeries.coeff_order_eq_zero.not.mpr hqP3_ord_n.1
    have hcM_ne : (R.qM 3).coeff (-n) ≠ 0 := by
      rw [hM3_w]; exact mul_ne_zero (by norm_num) hw_ne
    have hP_fac := (mul_eq_zero.mp haccP.symm).resolve_right hcP_ne
    have hM_fac := (mul_eq_zero.mp haccM.symm).resolve_right hcM_ne
    have hP_r : (n : κ) + c_α = 0 ∨ (((n + k - 1 : ℤ) : κ) + c_α) = 0 := by
      rcases mul_eq_zero.mp hP_fac with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hT_ne))
      · exact Or.inr h2
    have hM_r : ((-n : ℤ) : κ) - c_α = 0 ∨ (((-n + k - 1 : ℤ) : κ) - c_α) = 0 := by
      rcases mul_eq_zero.mp hM_fac with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hT_ne))
      · exact Or.inr h2
    rcases hP_r with h1 | h1
    · push_cast at h1 ⊢; linear_combination h1
    · rcases hM_r with h2 | h2
      · push_cast at h2 ⊢; linear_combination -h2
      · have h2k : (((2 * k - 2 : ℤ) : κ)) = 0 := by push_cast at h1 h2 ⊢; linear_combination h1 + h2
        have hk1 : k = 1 := by have hz := Int.cast_eq_zero.mp h2k; omega
        rw [hk1] at h1; push_cast at h1 ⊢; linear_combination h1
  -- Step 5: Switch to the inertial Laurent gauge (`r = -n`, `E_P.order = -n`, `E_M.order = n`):
  obtain ⟨E_P, E_M, hE_prod, hEP_ne, hEM_ne, hEP_ord, hEM_ord, hEP_c, hEM_c, hEP_cov, hEM_cov⟩ :=
    exists_inertial_gauge_of_int_residue R.hτ_ne hα (-n) (by simpa using hc_α_eq)
  let Dt (f : LaurentSeries κ) : LaurentSeries κ := R.τ_inv * derivLaurent f
  have hDt_eq_cov0 : ∀ f : LaurentSeries κ, Dt f = covDeriv R.τ_inv 0 f := by
    intro f; dsimp [Dt, covDeriv]; rw [zero_mul, add_zero]
  have hDt_add : ∀ f g : LaurentSeries κ, Dt (f + g) = Dt f + Dt g := by
    intro f g; dsimp [Dt]; rw [map_add, mul_add]
  have hDt_C_mul : ∀ (c : κ) (f : LaurentSeries κ),
      Dt (HahnSeries.C c * f) = HahnSeries.C c * Dt f := by
    intro c f; rw [hDt_eq_cov0, hDt_eq_cov0, covDeriv_C_mul]
  let Q_P (i : Fin 4) : LaurentSeries κ := E_P * R.qP i
  let Q_M (i : Fin 4) : LaurentSeries κ := E_M * R.qM i
  let X_P (j : Fin 4) : LaurentSeries κ := E_P * Y_P j
  let X_M (j : Fin 4) : LaurentSeries κ := E_M * Y_M j
  have hEP_ge : ((-n : ℤ) : WithTop ℤ) ≤ E_P.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hEP_ne, hEP_ord]
  have hEM_ge : ((n : ℤ) : WithTop ℤ) ≤ E_M.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hEM_ne, hEM_ord, neg_neg]
  have hXP_ge : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      (((-2 * n : ℤ) : WithTop ℤ) ≤ (X_P j).orderTop) ∧
        (X_P j).coeff (-2 * n) = (R.qP j).coeff (-n) := by
    intro j hj
    dsimp only [X_P]
    refine ⟨?_, ?_⟩
    · rw [show (-2 * n : ℤ) = -n + -n by omega]
      exact orderTop_mul_ge hEP_ge (hYP_ge j hj)
    · rw [show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hEP_ge (hYP_ge j hj),
          hEP_c, one_mul]
      dsimp only [Y_P]
      rw [HahnSeries.coeff_add]
      have h3_0 : (HahnSeries.C ((3 : κ)⁻¹) * R.qP 3).coeff (-n) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hP3_0, mul_zero]
      rw [h3_0, add_zero]
  have hXM_ge : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      (((2 * s + 2 * n : ℤ) : WithTop ℤ)) ≤ (X_M j).orderTop := by
    intro j hj
    dsimp only [X_M]
    rw [show (2 * s + 2 * n : ℤ) = n + (2 * s + n) by omega]
    exact orderTop_mul_ge hEM_ge (hYM_ge j hj)
  have hQP3_ord : Q_P 3 ≠ 0 ∧ (Q_P 3).order = 0 := by
    dsimp [Q_P]
    refine ⟨mul_ne_zero hEP_ne hqP3_ord_n.1, ?_⟩
    rw [HahnSeries.order_mul hEP_ne hqP3_ord_n.1, hEP_ord, hqP3_ord_n.2]; omega
  have hQM3_ord : Q_M 3 ≠ 0 ∧ (Q_M 3).order = 0 := by
    dsimp [Q_M]
    refine ⟨mul_ne_zero hEM_ne hqM3_ne, ?_⟩
    rw [HahnSeries.order_mul hEM_ne hqM3_ne, hEM_ord, hqM3_ord]; omega
  have hDt_QP : ∀ i : Fin 4, Dt (Q_P i) = E_P * R.vP i := by
    intro i; dsimp [Dt, Q_P]; rw [hEP_cov, R.hvP_eq i]
  have hDt_QM : ∀ i : Fin 4, Dt (Q_M i) = E_M * R.vM i := by
    intro i; dsimp [Dt, Q_M]; rw [hEM_cov, R.hvM_eq i]
  have hDt_XP : ∀ j : Fin 4, Dt (X_P j) = Dt (Q_P j) + HahnSeries.C ((3 : κ)⁻¹) * Dt (Q_P 3) := by
    intro j
    have hX : X_P j = Q_P j + HahnSeries.C ((3 : κ)⁻¹) * Q_P 3 := by dsimp [X_P, Y_P, Q_P]; ring
    rw [hX, hDt_add, hDt_C_mul]
  have hDt_XM : ∀ j : Fin 4, Dt (X_M j) = Dt (Q_M j) + HahnSeries.C ((3 : κ)⁻¹) * Dt (Q_M 3) := by
    intro j
    have hX : X_M j = Q_M j + HahnSeries.C ((3 : κ)⁻¹) * Q_M 3 := by dsimp [X_M, Y_M, Q_M]; ring
    rw [hX, hDt_add, hDt_C_mul]
  -- Inertial Jacobi conservation identities:
  have hsQP : Q_P 0 + Q_P 1 + Q_P 2 + Q_P 3 = 0 := by
    dsimp [Q_P]; have hsP := R.hsum_qP; rw [Fin.sum_univ_four] at hsP
    linear_combination E_P * hsP
  have hsQM : Q_M 0 + Q_M 1 + Q_M 2 + Q_M 3 = 0 := by
    dsimp [Q_M]; have hsM := R.hsum_qM; rw [Fin.sum_univ_four] at hsM
    linear_combination E_M * hsM
  have hsDtQP : Dt (Q_P 0) + Dt (Q_P 1) + Dt (Q_P 2) + Dt (Q_P 3) = 0 := by
    dsimp [Dt]
    rw [← mul_add, ← mul_add, ← mul_add, ← map_add, ← map_add, ← map_add, hsQP, map_zero,
        mul_zero]
  have hsDtQM : Dt (Q_M 0) + Dt (Q_M 1) + Dt (Q_M 2) + Dt (Q_M 3) = 0 := by
    dsimp [Dt]
    rw [← mul_add, ← mul_add, ← mul_add, ← map_add, ← map_add, ← map_add, hsQM, map_zero,
        mul_zero]
  have hIn_Q : X_P 0 * X_M 0 + X_P 1 * X_M 1 + X_P 2 * X_M 2 +
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * Q_P 3 * Q_M 3 = 1 := by
    have h1 : Q_P 0 * Q_M 0 + Q_P 1 * Q_M 1 + Q_P 2 * Q_M 2 + Q_P 3 * Q_M 3 = 1 := by
      have hIn := R.hinertia; rw [Fin.sum_univ_four] at hIn
      dsimp [Q_P, Q_M]
      calc (E_P * R.qP 0) * (E_M * R.qM 0) + (E_P * R.qP 1) * (E_M * R.qM 1) +
            (E_P * R.qP 2) * (E_M * R.qM 2) + (E_P * R.qP 3) * (E_M * R.qM 3)
          = (E_P * E_M) * (R.qP 0 * R.qM 0 + R.qP 1 * R.qM 1 + R.qP 2 * R.qM 2 +
              R.qP 3 * R.qM 3) := by ring
        _ = 1 := by rw [hE_prod, one_mul, hIn]
    rw [hJac_star Q_P Q_M hsQP hsQM] at h1
    have hXPe : ∀ j : Fin 4, Q_P j + HahnSeries.C ((3 : κ)⁻¹) * Q_P 3 = X_P j := by
      intro j; dsimp [X_P, Y_P, Q_P]; ring
    have hXMe : ∀ j : Fin 4, Q_M j + HahnSeries.C ((3 : κ)⁻¹) * Q_M 3 = X_M j := by
      intro j; dsimp [X_M, Y_M, Q_M]; ring
    rw [hXPe 0, hXPe 1, hXPe 2, hXMe 0, hXMe 1, hXMe 2] at h1
    exact h1
  have hKin_Q : Dt (X_P 0) * Dt (X_M 0) + Dt (X_P 1) * Dt (X_M 1) + Dt (X_P 2) * Dt (X_M 2) +
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * Dt (Q_P 3) * Dt (Q_M 3) =
      HahnSeries.C (algebraMap ℂ κ (R.U0 : ℂ)) := by
    have h1 : Dt (Q_P 0) * Dt (Q_M 0) + Dt (Q_P 1) * Dt (Q_M 1) +
        Dt (Q_P 2) * Dt (Q_M 2) + Dt (Q_P 3) * Dt (Q_M 3) =
        HahnSeries.C (algebraMap ℂ κ (R.U0 : ℂ)) := by
      simp only [hDt_QP, hDt_QM]
      have hK := R.hKin; rw [Fin.sum_univ_four] at hK
      calc (E_P * R.vP 0) * (E_M * R.vM 0) + (E_P * R.vP 1) * (E_M * R.vM 1) +
            (E_P * R.vP 2) * (E_M * R.vM 2) + (E_P * R.vP 3) * (E_M * R.vM 3)
          = (E_P * E_M) * (R.vP 0 * R.vM 0 + R.vP 1 * R.vM 1 + R.vP 2 * R.vM 2 +
              R.vP 3 * R.vM 3) := by ring
        _ = _ := by rw [hE_prod, one_mul, hK]
    rw [hJac_star (fun i => Dt (Q_P i)) (fun i => Dt (Q_M i)) hsDtQP hsDtQM] at h1
    rw [← hDt_XP 0, ← hDt_XP 1, ← hDt_XP 2, ← hDt_XM 0, ← hDt_XM 1, ← hDt_XM 2] at h1
    exact h1
  have hAng_Q : (X_P 0 * Dt (X_M 0) - X_M 0 * Dt (X_P 0)) +
      (X_P 1 * Dt (X_M 1) - X_M 1 * Dt (X_P 1)) +
      (X_P 2 * Dt (X_M 2) - X_M 2 * Dt (X_P 2)) +
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (Q_P 3 * Dt (Q_M 3) - Q_M 3 * Dt (Q_P 3)) =
      -2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ)) := by
    have h1 : (Q_P 0 * Dt (Q_M 0) - Q_M 0 * Dt (Q_P 0)) +
        (Q_P 1 * Dt (Q_M 1) - Q_M 1 * Dt (Q_P 1)) +
        (Q_P 2 * Dt (Q_M 2) - Q_M 2 * Dt (Q_P 2)) +
        (Q_P 3 * Dt (Q_M 3) - Q_M 3 * Dt (Q_P 3)) =
        -2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ)) := by
      simp only [hDt_QP, hDt_QM]; dsimp [Q_P, Q_M]
      have hA := R.hAng; rw [Fin.sum_univ_four] at hA
      calc ((E_P * R.qP 0) * (E_M * R.vM 0) - (E_M * R.qM 0) * (E_P * R.vP 0)) +
            ((E_P * R.qP 1) * (E_M * R.vM 1) - (E_M * R.qM 1) * (E_P * R.vP 1)) +
            ((E_P * R.qP 2) * (E_M * R.vM 2) - (E_M * R.qM 2) * (E_P * R.vP 2)) +
            ((E_P * R.qP 3) * (E_M * R.vM 3) - (E_M * R.qM 3) * (E_P * R.vP 3))
          = (E_P * E_M) * ((R.qP 0 * R.vM 0 - R.qM 0 * R.vP 0) +
              (R.qP 1 * R.vM 1 - R.qM 1 * R.vP 1) +
              (R.qP 2 * R.vM 2 - R.qM 2 * R.vP 2) +
              (R.qP 3 * R.vM 3 - R.qM 3 * R.vP 3)) := by ring
        _ = _ := by rw [hE_prod, one_mul, hA]
    have hXPe : ∀ j : Fin 4, X_P j = Q_P j + HahnSeries.C ((3 : κ)⁻¹) * Q_P 3 := by
      intro j; dsimp [X_P, Y_P, Q_P]; ring
    have hXMe : ∀ j : Fin 4, X_M j = Q_M j + HahnSeries.C ((3 : κ)⁻¹) * Q_M 3 := by
      intro j; dsimp [X_M, Y_M, Q_M]; ring
    rw [← h1, hDt_XP 0, hDt_XP 1, hDt_XP 2, hDt_XM 0, hDt_XM 1, hDt_XM 2,
        hXPe 0, hXPe 1, hXPe 2, hXMe 0, hXMe 1, hXMe 2, hc43]
    apply mul_left_cancel₀ (by norm_num : (3 : LaurentSeries κ) ≠ 0)
    linear_combination
      3 * HahnSeries.C ((3 : κ)⁻¹) * (Dt (Q_M 3) * hsQP - Q_M 3 * hsDtQP -
        Dt (Q_P 3) * hsQM + Q_P 3 * hsDtQM) +
      3 * (Q_P 3 * Dt (Q_M 3) - Q_M 3 * Dt (Q_P 3)) * (HahnSeries.C ((3 : κ)⁻¹) + 1) * hc3
  -- Step 6: Rule out `k = 1` unconditionally (`k ≤ 0`!), so `λ := 1 - k ≥ 1` ALWAYS:
  have hk_nonpos : k ≤ 0 := by
    by_contra hk_pos
    have hk1 : k = 1 := by omega
    have hτ_ord1 : (((1 : ℤ) : WithTop ℤ)) ≤ R.τ_inv.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero R.hτ_ne]
      change (((1 : ℤ) : WithTop ℤ)) ≤ ↑k
      rw [hk1]
    have hQP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_P 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hQP3_ord.1, hQP3_ord.2]
    have hQM3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_M 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hQM3_ord.1, hQM3_ord.2]
    have hext1 : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * Dt (Q_P 3) * Dt (Q_M 3)).orderTop := by
      have hd1 : ((1 : WithTop ℤ)) ≤ (Dt (Q_P 3)).orderTop := by
        dsimp [Dt]; have h := orderTop_mul_ge hτ_ord1 (orderTop_derivLaurent_nonneg _ hQP3_nn)
        rwa [add_zero] at h
      have hd2 : ((1 : WithTop ℤ)) ≤ (Dt (Q_M 3)).orderTop := by
        dsimp [Dt]; have h := orderTop_mul_ge hτ_ord1 (orderTop_derivLaurent_nonneg _ hQM3_nn)
        rwa [add_zero] at h
      exact le_trans (WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ (0 + 1) + 1))
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹)) hd1) hd2)
    have htri1 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        ((1 : WithTop ℤ)) ≤ (Dt (X_P j) * Dt (X_M j)).orderTop := by
      intro j hj
      have hd1 : (((-2 * n : ℤ) : WithTop ℤ)) ≤ (Dt (X_P j)).orderTop := by
        dsimp [Dt]
        have h := orderTop_mul_ge hτ_ord1 (orderTop_derivLaurent_ge _ (hXP_ge j hj).1)
        rwa [show (1 + (-2 * n - 1) : ℤ) = -2 * n by omega] at h
      have hd2 : (((2 * s + 2 * n : ℤ) : WithTop ℤ)) ≤ (Dt (X_M j)).orderTop := by
        dsimp [Dt]
        have h := orderTop_mul_ge hτ_ord1 (orderTop_derivLaurent_ge _ (hXM_ge j hj))
        rwa [show (1 + (2 * s + 2 * n - 1) : ℤ) = 2 * s + 2 * n by omega] at h
      exact le_trans (WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ -2 * n + (2 * s + 2 * n)))
        (orderTop_mul_ge hd1 hd2)
    have hU_ge1 : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C (algebraMap ℂ κ (R.U0 : ℂ)) : LaurentSeries κ).orderTop := by
      rw [← hKin_Q]
      exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge
        (htri1 0 (by simp)) (htri1 1 (by simp))) (htri1 2 (by simp))) hext1
    have hU0_z : algebraMap ℂ κ (R.U0 : ℂ) = 0 := by
      have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hU_ge1)
      rwa [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc
    have hU0_r : R.U0 = 0 :=
      Complex.ofReal_eq_zero.mp
        ((map_eq_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mp hU0_z)
    have h54 := R.hU0_sq; rw [hU0_r] at h54; norm_num at h54
  -- Step 7: Inertial triangle inertia `I_tri` (`(2s) ≤ I_tri.orderTop`, `I_tri.coeff (2s) = B`)
  -- and two-step physical-time integration of `Q_P 3` and `Q_M 3`!
  let I_tri := X_P 0 * X_M 0 + X_P 1 * X_M 1 + X_P 2 * X_M 2
  have hItri_ge : (((2 * s : ℤ) : WithTop ℤ)) ≤ I_tri.orderTop := by
    have ht : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        (((2 * s : ℤ) : WithTop ℤ)) ≤ (X_P j * X_M j).orderTop := by
      intro j hj
      rw [show (2 * s : ℤ) = -2 * n + (2 * s + 2 * n) by omega]
      exact orderTop_mul_ge (hXP_ge j hj).1 (hXM_ge j hj)
    exact orderTop_add_ge (orderTop_add_ge (ht 0 (by simp)) (ht 1 (by simp))) (ht 2 (by simp))
  let y (j : Fin 4) : κ := (X_M j).coeff (2 * s + 2 * n)
  let B : κ := I_tri.coeff (2 * s)
  have hB_def : B = (R.qP 0).coeff (-n) * y 0 + (R.qP 1).coeff (-n) * y 1 +
      (R.qP 2).coeff (-n) * y 2 := by
    dsimp only [B, I_tri, y]
    simp only [HahnSeries.coeff_add]
    have ht : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        (X_P j * X_M j).coeff (2 * s) = (R.qP j).coeff (-n) * (X_M j).coeff (2 * s + 2 * n) := by
      intro j hj
      have hcm := coeff_mul_at_sum_orderTop (hXP_ge j hj).1 (hXM_ge j hj)
      rw [show (-2 * n + (2 * s + 2 * n) : ℤ) = 2 * s by omega, (hXP_ge j hj).2] at hcm
      exact hcm
    rw [ht 0 (by simp), ht 1 (by simp), ht 2 (by simp)]
  have hy_sum : y 0 + y 1 + y 2 = 0 := by
    have hsum_XM : X_M 0 + X_M 1 + X_M 2 = 0 := by
      have hsM := R.hsum_qM; rw [Fin.sum_univ_four] at hsM
      dsimp [X_M, Y_M]
      linear_combination E_M * (hsM + R.qM 3 * hc3)
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (2 * s + 2 * n)) hsum_XM
    simpa [y] using hc
  have hPy_rel : ∀ (i j : Fin 4), i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      j ∈ ({0, 1, 2} : Finset (Fin 4)) → i ≠ j → (R.dM i j).order = s →
      ((R.qP j).coeff (-n) - (R.qP i).coeff (-n)) * (y j - y i) =
        ((R.uLeadZero s i j)⁻¹) ^ 2 := by
    intro i j hi hj hij ho
    have hd_sq_X : (R.dM i j) ^ 2 = (X_P j - X_P i) * (X_M j - X_M i) := by
      rw [R.hd_sq i j]; dsimp [X_P, X_M, Y_P, Y_M]
      calc (R.qP j - R.qP i) * (R.qM j - R.qM i)
          = (E_P * E_M) * ((R.qP j - R.qP i) * (R.qM j - R.qM i)) := by rw [hE_prod, one_mul]
        _ = _ := by ring
    have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (R.dM i j).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hij), ho]
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (2 * s)) hd_sq_X
    have hc_lhs : ((R.dM i j) ^ 2).coeff (2 * s) = ((R.uLeadZero s i j)⁻¹) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hd_ge hd_ge
      rw [← sq, show (s + s : ℤ) = 2 * s by omega, ← R.uLeadZero_inv_eq_dM_coeff hij ho, ← sq]
        at hcm
      exact hcm
    have hc_rhs : ((X_P j - X_P i) * (X_M j - X_M i)).coeff (2 * s) =
        ((R.qP j).coeff (-n) - (R.qP i).coeff (-n)) * (y j - y i) := by
      have hcm := coeff_mul_at_sum_orderTop
        (orderTop_sub_ge (hXP_ge j hj).1 (hXP_ge i hi).1)
        (orderTop_sub_ge (hXM_ge j hj) (hXM_ge i hi))
      rw [show (-2 * n + (2 * s + 2 * n) : ℤ) = 2 * s by omega,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub, (hXP_ge j hj).2, (hXP_ge i hi).2] at hcm
      exact hcm
    rw [hc_lhs, hc_rhs] at hc
    exact hc.symm
  have h3B_eq : (3 : κ) * B =
      ((R.uLeadZero s 0 1)⁻¹) ^ 2 + ((R.uLeadZero s 0 2)⁻¹) ^ 2 + ((R.uLeadZero s 1 2)⁻¹) ^ 2 := by
    rw [← hPy_rel 0 1 (by simp) (by simp) (by decide) ho01,
        ← hPy_rel 0 2 (by simp) (by simp) (by decide) ho02,
        ← hPy_rel 1 2 (by simp) (by simp) (by decide) ho12, hB_def]
    linear_combination hP_tri_sum * (y 0 + y 1 + y 2)
  -- Whenever `B = 0`, equal cubes give a contradiction on `X_P 0` and `X_M j0`:
  have hB_ne_zero : B ≠ 0 := by
    intro hB0
    have hsq0 : ((R.uLeadZero s 0 1)⁻¹) ^ 2 + ((R.uLeadZero s 0 2)⁻¹) ^ 2 +
        ((R.uLeadZero s 1 2)⁻¹) ^ 2 = 0 := by rw [← h3B_eq, hB0, mul_zero]
    obtain ⟨hc1, hc2, hc3_u⟩ := equal_cubes_of_sq_sum_zero_and_inv_sum_zero
      hu01_nz hu02_nz hu12_nz hu_sum hsq0
    let c_u := R.uLeadZero s 0 1 * R.uLeadZero s 0 2 * R.uLeadZero s 1 2
    have hcu_ne : c_u ≠ 0 := mul_ne_zero (mul_ne_zero hu01_nz hu02_nz) hu12_nz
    -- Compute `Dt (Dt (X_P 0))` at `-2n - 3s`:
    have hdd_QP : ∀ i : Fin 4,
        Dt (Dt (Q_P i)) = ∑ j ∈ Finset.univ.erase i, (R.rM i j) ^ 3 * (Q_P j - Q_P i) := by
      intro i
      rw [hDt_QP i]; dsimp [Dt, Q_P]; rw [hEP_cov, R.haccP_eq i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hdd_QM : ∀ i : Fin 4,
        Dt (Dt (Q_M i)) = ∑ j ∈ Finset.univ.erase i, (R.rM i j) ^ 3 * (Q_M j - Q_M i) := by
      intro i
      rw [hDt_QM i]; dsimp [Dt, Q_M]; rw [hEM_cov, R.haccM_eq i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hr3_n : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        (((3 * n : ℤ) : WithTop ℤ)) ≤ ((R.rM 3 j) ^ 3).orderTop := by
      intro j hj
      have hj3 : j ≠ 3 := by fin_cases j <;> simp at hj <;> decide
      have hr_n : (R.rM 3 j).order = n := by
        rw [hR_rM, (C.order_rM hj3.symm).1, C.hd_comm 3 j]
        fin_cases j <;> simp at hj <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2]
        · rw [hp2]; ring
        · rw [hp4]; ring
        · rw [hp5]; ring
      have hr_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 3 j).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hj3.symm), hr_n]
      rw [show (R.rM 3 j) ^ 3 = R.rM 3 j * R.rM 3 j * R.rM 3 j by ring,
          show (3 * n : ℤ) = (n + n) + n by omega]
      exact orderTop_mul_ge (orderTop_mul_ge hr_ge hr_ge) hr_ge
    have hdd_XP0 : ∃ F_Pc : LaurentSeries κ,
        (((n : ℤ) : WithTop ℤ) ≤ F_Pc.orderTop) ∧
        Dt (Dt (X_P 0)) = (R.rM 0 1) ^ 3 * (X_P 1 - X_P 0) +
          (R.rM 0 2) ^ 3 * (X_P 2 - X_P 0) + F_Pc := by
      let F_Pc := (R.rM 0 3) ^ 3 * (Q_P 3 - Q_P 0) +
        HahnSeries.C ((3 : κ)⁻¹) * ((R.rM 3 0) ^ 3 * (Q_P 0 - Q_P 3) +
          (R.rM 3 1) ^ 3 * (Q_P 1 - Q_P 3) + (R.rM 3 2) ^ 3 * (Q_P 2 - Q_P 3))
      refine ⟨F_Pc, ?_, ?_⟩
      · have hQP_ge2n : ∀ i : Fin 4, (((-2 * n : ℤ) : WithTop ℤ)) ≤ (Q_P i).orderTop := by
          intro i; dsimp only [Q_P]; rw [show (-2 * n : ℤ) = -n + -n by omega]
          exact orderTop_mul_ge hEP_ge (hPR i)
        have ht : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
            (((n : ℤ) : WithTop ℤ)) ≤ ((R.rM 3 j) ^ 3 * (Q_P j - Q_P 3)).orderTop := by
          intro j hj; rw [show (n : ℤ) = 3 * n + (-2 * n) by omega]
          exact orderTop_mul_ge (hr3_n j hj) (orderTop_sub_ge (hQP_ge2n j) (hQP_ge2n 3))
        have ht0 : (((n : ℤ) : WithTop ℤ)) ≤ ((R.rM 0 3) ^ 3 * (Q_P 3 - Q_P 0)).orderTop := by
          rw [R.hr_comm 0 3, show (n : ℤ) = 3 * n + (-2 * n) by omega]
          exact orderTop_mul_ge (hr3_n 0 (by simp)) (orderTop_sub_ge (hQP_ge2n 3) (hQP_ge2n 0))
        dsimp [F_Pc]
        refine orderTop_add_ge ht0 ?_
        have h1 := orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹))
          (orderTop_add_ge (orderTop_add_ge (ht 0 (by simp)) (ht 1 (by simp))) (ht 2 (by simp)))
        rwa [zero_add] at h1
      · rw [hDt_XP 0, hDt_add, hDt_C_mul, hdd_QP 0, hdd_QP 3]
        simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self,
          mul_zero, sub_zero]
        dsimp [F_Pc, X_P, Y_P, Q_P]; ring
    obtain ⟨F_Pc, hFPc_ge, hdd_XP0_eq⟩ := hdd_XP0
    have hr3_s : ∀ {a b : Fin 4} (hab : a ≠ b),
        (((-3 * s : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 3).orderTop) ∧
          ((R.rM a b) ^ 3).coeff (-3 * s) = (R.uLeadZero s a b) ^ 3 := by
      intro a b hab
      have hr1 := R.rM_orderTop_ge_neg_max hmaxR hab
      have hr2 : (((-2 * s : ℤ) : WithTop ℤ)) ≤ ((R.rM a b) ^ 2).orderTop := by
        rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr1 hr1
      have hr2c : ((R.rM a b) ^ 2).coeff (-2 * s) = (R.uLeadZero s a b) ^ 2 := by
        have hcm := coeff_mul_at_sum_orderTop hr1 hr1
        rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm
        exact hcm
      refine ⟨?_, ?_⟩
      · rw [show (R.rM a b) ^ 3 = (R.rM a b) ^ 2 * R.rM a b by ring,
            show (-3 * s : ℤ) = -2 * s + -s by omega]
        exact orderTop_mul_ge hr2 hr1
      · have hcm := coeff_mul_at_sum_orderTop hr2 hr1
        rw [show (R.rM a b) ^ 2 * R.rM a b = (R.rM a b) ^ 3 by ring,
            show (-2 * s + -s : ℤ) = -3 * s by omega, hr2c] at hcm
        rw [hcm]; dsimp [uLeadZero]; ring
    have hXP0_rhs_c : (Dt (Dt (X_P 0))).coeff (-2 * n - 3 * s) =
        -3 * c_u * (R.qP 0).coeff (-n) := by
      rw [hdd_XP0_eq, HahnSeries.coeff_add, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hFPc_ge), add_zero]
      have hcm1 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (0 : Fin 4) ≠ 1)).1
        (orderTop_sub_ge (hXP_ge 1 (by simp)).1 (hXP_ge 0 (by simp)).1)
      have hcm2 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (0 : Fin 4) ≠ 2)).1
        (orderTop_sub_ge (hXP_ge 2 (by simp)).1 (hXP_ge 0 (by simp)).1)
      rw [show (-3 * s + -2 * n : ℤ) = -2 * n - 3 * s by omega] at hcm1 hcm2
      rw [hcm1, hcm2, (hr3_s (by decide)).2, (hr3_s (by decide)).2, hc1, hc2,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          (hXP_ge 0 (by simp)).2, (hXP_ge 1 (by simp)).2, (hXP_ge 2 (by simp)).2]
      linear_combination c_u * hP_tri_sum
    obtain ⟨hk_ge_23s, _, _⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
      ⟨0, hP_tri_nz 0 (by simp)⟩ ⟨0, hw_ne⟩ hα
    have hα0 : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : LaurentSeries κ) * R.τ_inv⁻¹).orderTop := by simp
    have hc0 : ((0 : LaurentSeries κ) * R.τ_inv⁻¹).coeff (-1) = 0 := by simp
    obtain ⟨hXP0_dd_ge, hXP0_dd_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα0
      (hXP_ge 0 (by simp)).1
    rw [← hDt_eq_cov0, ← hDt_eq_cov0] at hXP0_dd_ge
    rw [← hDt_eq_cov0, ← hDt_eq_cov0, hc0, (hXP_ge 0 (by simp)).2] at hXP0_dd_c
    have hk_eq_23s : 2 * k = 2 - 3 * s := by
      by_contra hne_k
      have hgt_k : 2 - 3 * s < 2 * k := lt_of_le_of_ne hk_ge_23s (Ne.symm hne_k)
      have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr
          (by dsimp only [k] at hgt_k; omega : -2 * n - 3 * s < -2 * n + 2 * R.τ_inv.order - 2)).trans_le
          hXP0_dd_ge)
      rw [hXP0_rhs_c] at hz
      exact mul_ne_zero (mul_ne_zero (by norm_num) hcu_ne) (hP_tri_nz 0 (by simp)) hz
    rw [show -2 * n + 2 * k - 2 = -2 * n - 3 * s by omega, hXP0_rhs_c] at hXP0_dd_c
    have hmult_P : T_inv ^ 2 * ((-2 * n : ℤ) : κ) * (((-2 * n + k - 1 : ℤ) : κ)) = -3 * c_u := by
      apply mul_right_cancel₀ (hP_tri_nz 0 (by simp))
      rw [add_zero, add_zero] at hXP0_dd_c
      exact hXP0_dd_c.symm
    have hy01_nz : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hrel := hPy_rel 0 1 (by simp) (by simp) (by decide) ho01
      rw [hboth.1, hboth.2, sub_self, mul_zero] at hrel
      exact pow_ne_zero 2 (inv_ne_zero hu01_nz) hrel.symm
    have hXM_mult_of_nz : ∀ j0 ∈ ({0, 1} : Finset (Fin 4)), y j0 ≠ 0 →
        T_inv ^ 2 * (((2 * s + 2 * n : ℤ) : κ)) *
          (((2 * s + 2 * n + k - 1 : ℤ) : κ)) = -3 * c_u := by
      intro j0 hj0 hy_nz
      have hQM_ge0 : ∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (Q_M i).orderTop := by
        intro i; dsimp only [Q_M]; rw [show (0 : ℤ) = n + -n by omega]
        exact orderTop_mul_ge hEM_ge (hMR i)
      obtain ⟨_, hXM_dd_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα0
        (hXM_ge j0 (by fin_cases j0 <;> simp at hj0 ⊢))
      rw [← hDt_eq_cov0, ← hDt_eq_cov0, hc0,
          show (2 * s + 2 * n) + 2 * k - 2 = 2 * n - s by omega] at hXM_dd_c
      have hXM_rhs_c : (Dt (Dt (X_M j0))).coeff (2 * n - s) = -3 * c_u * y j0 := by
        rw [hDt_XM j0, hDt_add, hDt_C_mul, hdd_QM j0, hdd_QM 3]
        simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self,
          mul_zero, sub_zero, add_zero]
        have ht3 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
            (((3 * n : ℤ) : WithTop ℤ)) ≤ ((R.rM 3 j) ^ 3 * (Q_M j - Q_M 3)).orderTop := by
          intro j hj; rw [show (3 * n : ℤ) = 3 * n + 0 by omega]
          exact orderTop_mul_ge (hr3_n j hj) (orderTop_sub_ge (hQM_ge0 j) (hQM_ge0 3))
        have hcross3_0 : (HahnSeries.C ((3 : κ)⁻¹) * ((R.rM 3 0) ^ 3 * (Q_M 0 - Q_M 3) +
            (R.rM 3 1) ^ 3 * (Q_M 1 - Q_M 3) + (R.rM 3 2) ^ 3 * (Q_M 2 - Q_M 3))).coeff
            (2 * n - s) = 0 := by
          refine HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : 2 * n - s < 0 + 3 * n)) ?_)
          exact orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹))
            (orderTop_add_ge (orderTop_add_ge (ht3 0 (by simp)) (ht3 1 (by simp))) (ht3 2 (by simp)))
        fin_cases j0 <;> simp at hj0 <;> simp only [fin4_mk0, fin4_mk1] at * <;>
          simp only [sub_self, mul_zero, zero_add, add_zero]
        · have hj3_0 : ((R.rM 0 3) ^ 3 * (Q_M 3 - Q_M 0)).coeff (2 * n - s) = 0 := by
            rw [R.hr_comm 0 3]
            refine HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : 2 * n - s < 3 * n + 0))
                (orderTop_mul_ge (hr3_n 0 (by simp)) (orderTop_sub_ge (hQM_ge0 3) (hQM_ge0 0))))
          have hsub_XM : ∀ b : Fin 4, Q_M b - Q_M 0 = X_M b - X_M 0 := by
            intro b; dsimp [X_M, Y_M, Q_M]; ring
          have hcm1 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (0 : Fin 4) ≠ 1)).1
            (orderTop_sub_ge (hXM_ge 1 (by simp)) (hXM_ge 0 (by simp)))
          have hcm2 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (0 : Fin 4) ≠ 2)).1
            (orderTop_sub_ge (hXM_ge 2 (by simp)) (hXM_ge 0 (by simp)))
          rw [show (-3 * s + (2 * s + 2 * n) : ℤ) = 2 * n - s by omega] at hcm1 hcm2
          rw [HahnSeries.coeff_add, hcross3_0, add_zero, HahnSeries.coeff_add, hj3_0,
              add_zero, HahnSeries.coeff_add, hsub_XM 1, hsub_XM 2,
              hcm1, hcm2, (hr3_s (by decide)).2, (hr3_s (by decide)).2, hc1, hc2,
              HahnSeries.coeff_sub, HahnSeries.coeff_sub]
          dsimp [y] at hy_sum ⊢
          linear_combination c_u * hy_sum
        · have hj3_1 : ((R.rM 1 3) ^ 3 * (Q_M 3 - Q_M 1)).coeff (2 * n - s) = 0 := by
            rw [R.hr_comm 1 3]
            refine HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : 2 * n - s < 3 * n + 0))
                (orderTop_mul_ge (hr3_n 1 (by simp)) (orderTop_sub_ge (hQM_ge0 3) (hQM_ge0 1))))
          have hsub_XM : ∀ b : Fin 4, Q_M b - Q_M 1 = X_M b - X_M 1 := by
            intro b; dsimp [X_M, Y_M, Q_M]; ring
          have hcm1 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (0 : Fin 4) ≠ 1)).1
            (orderTop_sub_ge (hXM_ge 0 (by simp)) (hXM_ge 1 (by simp)))
          have hcm2 := coeff_mul_at_sum_orderTop (hr3_s (by decide : (1 : Fin 4) ≠ 2)).1
            (orderTop_sub_ge (hXM_ge 2 (by simp)) (hXM_ge 1 (by simp)))
          rw [show (-3 * s + (2 * s + 2 * n) : ℤ) = 2 * n - s by omega] at hcm1 hcm2
          rw [HahnSeries.coeff_add, hcross3_0, add_zero, HahnSeries.coeff_add, hj3_1, add_zero,
              HahnSeries.coeff_add, R.hr_comm 1 0, hsub_XM 0, hsub_XM 2,
              hcm1, hcm2, (hr3_s (by decide)).2, (hr3_s (by decide)).2, hc1, hc3_u,
              HahnSeries.coeff_sub, HahnSeries.coeff_sub]
          dsimp [y] at hy_sum ⊢
          linear_combination c_u * hy_sum
      rw [hXM_rhs_c] at hXM_dd_c
      apply mul_right_cancel₀ hy_nz
      rw [add_zero, add_zero] at hXM_dd_c
      exact hXM_dd_c.symm
    have hmult_M : T_inv ^ 2 * (((2 * s + 2 * n : ℤ) : κ)) *
        (((2 * s + 2 * n + k - 1 : ℤ) : κ)) = -3 * c_u := by
      rcases hy01_nz with h0 | h1
      · exact hXM_mult_of_nz 0 (by simp) h0
      · exact hXM_mult_of_nz 1 (by simp) h1
    have hint_eq : ((((-2 * n) * (-2 * n + k - 1) -
        (2 * s + 2 * n) * (2 * s + 2 * n + k - 1) : ℤ) : κ)) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hT_ne)
      rw [mul_zero]; push_cast at hmult_P hmult_M ⊢
      linear_combination hmult_P - hmult_M
    have hz := Int.cast_eq_zero.mp hint_eq
    have hfac : (-2 * n) * (-2 * n + k - 1) - (2 * s + 2 * n) * (2 * s + 2 * n + k - 1) =
        (-2 * (s + 2 * n)) * (2 * s + k - 1) := by ring
    rw [hfac] at hz
    rcases mul_eq_zero.mp hz with h1 | h2 <;> omega
  -- Step 8: Since `B ≠ 0` and `k ≤ 0` (`λ := 1 - k ≥ 1`, `2λ ≤ 3s`), integrate `Q_P 3` and `Q_M 3`!
  obtain ⟨hk_ge_23s, _, _⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
    ⟨0, hP_tri_nz 0 (by simp)⟩ ⟨0, hw_ne⟩ hα
  let lam : ℤ := 1 - k
  have hlam_pos : 1 ≤ lam := by dsimp [lam]; omega
  have h2lam_le : 2 * lam ≤ 3 * s := by dsimp [lam]; omega
  obtain ⟨τ, hτ_ser_ne, hτ_ser_ord, hDt_τ, htwo_step⟩ :=
    two_step_inertial_time_expansion R.hτ_ne hk_nonpos
  change τ.order = lam at hτ_ser_ord
  have hQP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_P 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hQP3_ord.1, hQP3_ord.2]
  have hQM3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_M 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hQM3_ord.1, hQM3_ord.2]
  have hddQP3_ge : ((n : WithTop ℤ)) ≤ (Dt (Dt (Q_P 3))).orderTop := by
    have heq : Dt (Dt (Q_P 3)) = E_P * covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 3)) := by
      rw [hDt_QP 3]; dsimp [Dt]; rw [hEP_cov, R.hvP_eq 3]
    rw [heq, show (n : ℤ) = -n + 2 * n by omega]
    exact orderTop_mul_ge hEP_ge hF3_weak.1
  have hddQM3_ge : ((n : WithTop ℤ)) ≤ (Dt (Dt (Q_M 3))).orderTop := by
    have heq : Dt (Dt (Q_M 3)) =
        E_M * covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3)) := by
      rw [hDt_QM 3]; dsimp [Dt]; rw [hEM_cov, R.hvM_eq 3]
    refine le_trans (WithTop.coe_le_coe.mpr (by omega : n ≤ n + 2 * n)) ?_
    rw [heq]; exact orderTop_mul_ge hEM_ge hF3_weak.2
  obtain ⟨hRVP, hRP⟩ := htwo_step (Q_P 3) n hn hQP3_nn hddQP3_ge
  obtain ⟨hRVM, hRM⟩ := htwo_step (Q_M 3) n hn hQM3_nn hddQM3_ge
  let wP0 := (Q_P 3).coeff 0
  let wM0 := (Q_M 3).coeff 0
  let vP0 := (Dt (Q_P 3)).coeff 0
  let vM0 := (Dt (Q_M 3)).coeff 0
  have hwP0_ne : wP0 ≠ 0 := by
    dsimp [wP0]; rw [← hQP3_ord.2]; exact HahnSeries.coeff_order_eq_zero.not.mpr hQP3_ord.1
  have hwM0_ne : wM0 ≠ 0 := by
    dsimp [wM0]; rw [← hQM3_ord.2]; exact HahnSeries.coeff_order_eq_zero.not.mpr hQM3_ord.1
  let R_P := Q_P 3 - HahnSeries.C wP0 - HahnSeries.C vP0 * τ
  let R_M := Q_M 3 - HahnSeries.C wM0 - HahnSeries.C vM0 * τ
  let RV_P := Dt (Q_P 3) - HahnSeries.C vP0
  let RV_M := Dt (Q_M 3) - HahnSeries.C vM0
  change (((lam + n : ℤ) : WithTop ℤ)) ≤ RV_P.orderTop at hRVP
  change (((2 * lam + n : ℤ) : WithTop ℤ)) ≤ R_P.orderTop at hRP
  change (((lam + n : ℤ) : WithTop ℤ)) ≤ RV_M.orderTop at hRVM
  change (((2 * lam + n : ℤ) : WithTop ℤ)) ≤ R_M.orderTop at hRM
  have hτ_ge_lam : ((lam : WithTop ℤ)) ≤ τ.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hτ_ser_ne, hτ_ser_ord]
  have hτ_nn : ((0 : ℤ) : WithTop ℤ) ≤ τ.orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hτ_ge_lam
  -- Expand `Q_P 3 * Q_M 3`:
  let Rem_W := (HahnSeries.C wP0 + HahnSeries.C vP0 * τ) * R_M +
    R_P * (HahnSeries.C wM0 + HahnSeries.C vM0 * τ) + R_P * R_M
  have hQPQM_eq : Q_P 3 * Q_M 3 =
      HahnSeries.C (wP0 * wM0) + HahnSeries.C (wP0 * vM0 + wM0 * vP0) * τ +
      HahnSeries.C (vP0 * vM0) * τ ^ 2 + Rem_W := by
    dsimp [Rem_W, R_P, R_M]
    have hm1 : HahnSeries.C (wP0 * wM0) = (HahnSeries.C wP0 : LaurentSeries κ) * HahnSeries.C wM0 :=
      map_mul (HahnSeries.C : κ →+* LaurentSeries κ) wP0 wM0
    have hm2 : HahnSeries.C (wP0 * vM0 + wM0 * vP0) =
        (HahnSeries.C wP0 : LaurentSeries κ) * HahnSeries.C vM0 +
          HahnSeries.C wM0 * HahnSeries.C vP0 := by
      rw [map_add (HahnSeries.C : κ →+* LaurentSeries κ),
          map_mul (HahnSeries.C : κ →+* LaurentSeries κ),
          map_mul (HahnSeries.C : κ →+* LaurentSeries κ)]
    have hm3 : HahnSeries.C (vP0 * vM0) = (HahnSeries.C vP0 : LaurentSeries κ) * HahnSeries.C vM0 :=
      map_mul (HahnSeries.C : κ →+* LaurentSeries κ) vP0 vM0
    rw [hm1, hm2, hm3]
    ring
  have hRemW_ge : (((2 * lam + n : ℤ) : WithTop ℤ)) ≤ Rem_W.orderTop := by
    have hlinP_nn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C wP0 + HahnSeries.C vP0 * τ).orderTop := by
      refine orderTop_add_ge (orderTop_C_nonneg wP0) ?_
      have h := orderTop_mul_ge (orderTop_C_nonneg vP0) hτ_nn; rwa [zero_add] at h
    have hlinM_nn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C wM0 + HahnSeries.C vM0 * τ).orderTop := by
      refine orderTop_add_ge (orderTop_C_nonneg wM0) ?_
      have h := orderTop_mul_ge (orderTop_C_nonneg vM0) hτ_nn; rwa [zero_add] at h
    dsimp [Rem_W]
    refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
    · have h := orderTop_mul_ge hlinP_nn hRM; rwa [zero_add] at h
    · have h := orderTop_mul_ge hRP hlinM_nn; rwa [add_zero] at h
    · have h := orderTop_mul_ge hRP hRM
      exact le_trans (WithTop.coe_le_coe.mpr
        (by omega : 2 * lam + n ≤ (2 * lam + n) + (2 * lam + n))) h
  have hc43_ne : ((4 : κ) * (3 : κ)⁻¹) ≠ 0 := by norm_num
  have hτ_c_ne : τ.coeff lam ≠ 0 := by
    rw [← hτ_ser_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hτ_ser_ne
  have hIn_Q' : I_tri + HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (Q_P 3 * Q_M 3) = 1 := by
    dsimp [I_tri]; linear_combination hIn_Q
  -- Linear `τ` term of `hIn_Q'` at `lam` (`1 ≤ lam < 2s`) gives `wP0 * vM0 + wM0 * vP0 = 0`:
  have horth : wP0 * vM0 + wM0 * vP0 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff lam) hIn_Q'
    have h1_0 : (1 : LaurentSeries κ).coeff lam = 0 :=
      HahnSeries.coeff_single_of_ne (by omega)
    have hIt_0 : I_tri.coeff lam = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hItri_ge)
    have hτ2_ge : (((2 * lam : ℤ) : WithTop ℤ)) ≤ (τ ^ 2).orderTop := by
      rw [sq, show (2 * lam : ℤ) = lam + lam by omega]; exact orderTop_mul_ge hτ_ge_lam hτ_ge_lam
    have hτ2_0 : (HahnSeries.C (vP0 * vM0) * τ ^ 2).coeff lam = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hτ2_ge), mul_zero]
    have hRem_0 : Rem_W.coeff lam = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hRemW_ge)
    have hC_0 : (HahnSeries.C (wP0 * wM0) : LaurentSeries κ).coeff lam = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    rw [HahnSeries.coeff_add, hIt_0, zero_add, h1_0, HahnSeries.C_apply,
        HahnSeries.coeff_single_zero_mul, hQPQM_eq, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_add, hC_0, zero_add, hτ2_0, add_zero, hRem_0, add_zero,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hc43_ne)).resolve_right hτ_c_ne
  rw [horth, map_zero, zero_mul, add_zero] at hQPQM_eq
  -- Rule out `lam > s` (gives `B = 0`, contradicting `hB_ne_zero`):
  have hlam_le_s : lam ≤ s := by
    by_contra hgt
    push Not at hgt
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (2 * s)) hIn_Q'
    have h1_0 : (1 : LaurentSeries κ).coeff (2 * s) = 0 :=
      HahnSeries.coeff_single_of_ne (by omega)
    have hτ2_ge : (((2 * lam : ℤ) : WithTop ℤ)) ≤ (τ ^ 2).orderTop := by
      rw [sq, show (2 * lam : ℤ) = lam + lam by omega]; exact orderTop_mul_ge hτ_ge_lam hτ_ge_lam
    have hτ2_0 : (HahnSeries.C (vP0 * vM0) * τ ^ 2).coeff (2 * s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hτ2_ge), mul_zero]
    have hRem_0 : Rem_W.coeff (2 * s) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hRemW_ge)
    have hC_0 : (HahnSeries.C (wP0 * wM0) : LaurentSeries κ).coeff (2 * s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have hQPQM_0 : (Q_P 3 * Q_M 3).coeff (2 * s) = 0 := by
      rw [hQPQM_eq, HahnSeries.coeff_add, HahnSeries.coeff_add, hC_0, zero_add, hτ2_0, zero_add,
          hRem_0]
    rw [HahnSeries.coeff_add, h1_0, HahnSeries.C_apply,
        HahnSeries.coeff_single_zero_mul, hQPQM_0, mul_zero, add_zero] at hc
    exact hB_ne_zero hc
  -- Rule out `lam < s` (gives `vP0 * vM0 = 0`, hence `vP0 = vM0 = 0`, hence `U0 = 0`!):
  have hlam_ge_s : s ≤ lam := by
    by_contra hlt
    push Not at hlt
    have hvPvM0 : vP0 * vM0 = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff (2 * lam)) hIn_Q'
      have h1_0 : (1 : LaurentSeries κ).coeff (2 * lam) = 0 :=
        HahnSeries.coeff_single_of_ne (by omega)
      have hIt_0 : I_tri.coeff (2 * lam) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hItri_ge)
      have hRem_0 : Rem_W.coeff (2 * lam) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hRemW_ge)
      have hC_0 : (HahnSeries.C (wP0 * wM0) : LaurentSeries κ).coeff (2 * lam) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      have hτ2_c : (τ ^ 2).coeff (2 * lam) = (τ.coeff lam) ^ 2 := by
        have hcm := coeff_mul_at_sum_orderTop hτ_ge_lam hτ_ge_lam
        rw [← sq, ← sq, show (lam + lam : ℤ) = 2 * lam by omega] at hcm
        exact hcm
      rw [HahnSeries.coeff_add, hIt_0, zero_add, h1_0, HahnSeries.C_apply,
          HahnSeries.coeff_single_zero_mul, hQPQM_eq, HahnSeries.coeff_add, HahnSeries.coeff_add,
          hC_0, zero_add, hRem_0, add_zero, HahnSeries.C_apply,
          HahnSeries.coeff_single_zero_mul, hτ2_c] at hc
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hc43_ne)).resolve_right
        (pow_ne_zero 2 hτ_c_ne)
    have hv0_both : vP0 = 0 ∧ vM0 = 0 := by
      rcases mul_eq_zero.mp hvPvM0 with h1 | h2
      · rw [h1, mul_zero, add_zero] at horth
        exact ⟨h1, (mul_eq_zero.mp horth).resolve_left hwP0_ne⟩
      · rw [h2, mul_zero, zero_add] at horth
        exact ⟨(mul_eq_zero.mp horth).resolve_left hwM0_ne, h2⟩
    have hdQP3_ge : ((1 : WithTop ℤ)) ≤ (Dt (Q_P 3)).orderTop := by
      have heq : Dt (Q_P 3) = RV_P := by
        dsimp [RV_P]; rw [hv0_both.1, map_zero, sub_zero]
      rw [heq]; exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hRVP
    have hdQM3_ge : ((1 : WithTop ℤ)) ≤ (Dt (Q_M 3)).orderTop := by
      have heq : Dt (Q_M 3) = RV_M := by
        dsimp [RV_M]; rw [hv0_both.2, map_zero, sub_zero]
      rw [heq]; exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hRVM
    have hext1 : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * Dt (Q_P 3) * Dt (Q_M 3)).orderTop :=
      le_trans (WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ (0 + 1) + 1))
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹)) hdQP3_ge) hdQM3_ge)
    have hτ_ge_k : ((k : WithTop ℤ)) ≤ R.τ_inv.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero R.hτ_ne]
    have htri1 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        ((1 : WithTop ℤ)) ≤ (Dt (X_P j) * Dt (X_M j)).orderTop := by
      intro j hj
      have hd1 : (((k + (-2 * n - 1) : ℤ) : WithTop ℤ)) ≤ (Dt (X_P j)).orderTop :=
        orderTop_mul_ge hτ_ge_k (orderTop_derivLaurent_ge _ (hXP_ge j hj).1)
      have hd2 : (((k + (2 * s + 2 * n - 1) : ℤ) : WithTop ℤ)) ≤ (Dt (X_M j)).orderTop :=
        orderTop_mul_ge hτ_ge_k (orderTop_derivLaurent_ge _ (hXM_ge j hj))
      exact le_trans (WithTop.coe_le_coe.mpr (by dsimp [lam] at hlt; omega))
        (orderTop_mul_ge hd1 hd2)
    have hU_ge1 : ((1 : WithTop ℤ)) ≤
        (HahnSeries.C (algebraMap ℂ κ (R.U0 : ℂ)) : LaurentSeries κ).orderTop := by
      rw [← hKin_Q]
      exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge
        (htri1 0 (by simp)) (htri1 1 (by simp))) (htri1 2 (by simp))) hext1
    have hU0_z : algebraMap ℂ κ (R.U0 : ℂ) = 0 := by
      have hc := HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hU_ge1)
      rwa [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc
    have hU0_r : R.U0 = 0 :=
      Complex.ofReal_eq_zero.mp
        ((map_eq_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mp hU0_z)
    have h54 := R.hU0_sq; rw [hU0_r] at h54; norm_num at h54
  -- Step 9: `lam = s` (`k = 1 - s`): take `coeff s` of `hAng_Q` for final contradiction!
  have hlam_eq_s : lam = s := le_antisymm hlam_le_s hlam_ge_s
  have hk_eq_1s : k = 1 - s := by dsimp [lam] at hlam_eq_s; omega
  rw [hlam_eq_s] at hRVP hRP hRVM hRM
  have hAng_rhs_s : (-2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ))).coeff s = 0 := by
    have h2e : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
      rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
          map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
    rw [mul_comm (-2 * R.i_sign), h2e, ← mul_assoc,
        ← map_mul (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_zero_mul, R.i_sign_coeff_of_ne_zero (by omega), mul_zero]
  have hAng_ext_s : (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) *
      (Q_P 3 * Dt (Q_M 3) - Q_M 3 * Dt (Q_P 3))).coeff s = 0 := by
    let Rem_Ang := (HahnSeries.C wP0 + HahnSeries.C vP0 * τ) * RV_M +
      R_P * Dt (Q_M 3) - (HahnSeries.C wM0 + HahnSeries.C vM0 * τ) * RV_P -
      R_M * Dt (Q_P 3)
    have hext_ang_eq : Q_P 3 * Dt (Q_M 3) - Q_M 3 * Dt (Q_P 3) =
        HahnSeries.C (wP0 * vM0 - wM0 * vP0) + Rem_Ang := by
      dsimp [Rem_Ang, R_P, R_M, RV_P, RV_M]
      have hm : HahnSeries.C (wP0 * vM0 - wM0 * vP0) =
          (HahnSeries.C wP0 : LaurentSeries κ) * HahnSeries.C vM0 -
            HahnSeries.C wM0 * HahnSeries.C vP0 := by
        rw [map_sub (HahnSeries.C : κ →+* LaurentSeries κ),
            map_mul (HahnSeries.C : κ →+* LaurentSeries κ),
            map_mul (HahnSeries.C : κ →+* LaurentSeries κ)]
      rw [hm]; ring
    have hlinP_nn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C wP0 + HahnSeries.C vP0 * τ).orderTop := by
      refine orderTop_add_ge (orderTop_C_nonneg wP0) ?_
      have h := orderTop_mul_ge (orderTop_C_nonneg vP0) hτ_nn; rwa [zero_add] at h
    have hlinM_nn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C wM0 + HahnSeries.C vM0 * τ).orderTop := by
      refine orderTop_add_ge (orderTop_C_nonneg wM0) ?_
      have h := orderTop_mul_ge (orderTop_C_nonneg vM0) hτ_nn; rwa [zero_add] at h
    have hdQP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Dt (Q_P 3)).orderTop := by
      rw [show Dt (Q_P 3) = HahnSeries.C vP0 + RV_P by dsimp [RV_P]; ring]
      exact orderTop_add_ge (orderTop_C_nonneg vP0)
        (le_trans (WithTop.coe_le_coe.mpr (by omega)) hRVP)
    have hdQM3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Dt (Q_M 3)).orderTop := by
      rw [show Dt (Q_M 3) = HahnSeries.C vM0 + RV_M by dsimp [RV_M]; ring]
      exact orderTop_add_ge (orderTop_C_nonneg vM0)
        (le_trans (WithTop.coe_le_coe.mpr (by omega)) hRVM)
    have hRemA_ge : (((s + n : ℤ) : WithTop ℤ)) ≤ Rem_Ang.orderTop := by
      dsimp [Rem_Ang]
      refine orderTop_sub_ge (orderTop_sub_ge (orderTop_add_ge ?_ ?_) ?_) ?_
      · exact (WithTop.coe_le_coe.mpr (by omega : s + n ≤ 0 + (s + n))).trans
          (orderTop_mul_ge hlinP_nn hRVM)
      · exact (WithTop.coe_le_coe.mpr (by omega : s + n ≤ (2 * s + n) + 0)).trans
          (orderTop_mul_ge hRP hdQM3_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : s + n ≤ 0 + (s + n))).trans
          (orderTop_mul_ge hlinM_nn hRVP)
      · exact (WithTop.coe_le_coe.mpr (by omega : s + n ≤ (2 * s + n) + 0)).trans
          (orderTop_mul_ge hRM hdQP3_nn)
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hext_ang_eq, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), zero_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hRemA_ge), mul_zero]
  have hτ_ge_k : ((k : WithTop ℤ)) ≤ R.τ_inv.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero R.hτ_ne]
  have hAng_tri_j : ∀ j ∈ ({0, 1, 2} : Finset (Fin 4)),
      (X_P j * Dt (X_M j) - X_M j * Dt (X_P j)).coeff s =
        T_inv * (((2 * s + 4 * n : ℤ) : κ)) * ((R.qP j).coeff (-n) * y j) := by
    intro j hj
    have hdXM_ge : (((s + 2 * n : ℤ) : WithTop ℤ)) ≤ (Dt (X_M j)).orderTop := by
      dsimp [Dt]
      have h := orderTop_mul_ge hτ_ge_k (orderTop_derivLaurent_ge _ (hXM_ge j hj))
      rwa [show (k + (2 * s + 2 * n - 1) : ℤ) = s + 2 * n by omega] at h
    have hdXP_ge : (((-s - 2 * n : ℤ) : WithTop ℤ)) ≤ (Dt (X_P j)).orderTop := by
      dsimp [Dt]
      have h := orderTop_mul_ge hτ_ge_k (orderTop_derivLaurent_ge _ (hXP_ge j hj).1)
      rwa [show (k + (-2 * n - 1) : ℤ) = -s - 2 * n by omega] at h
    have hdXM_c : (Dt (X_M j)).coeff (s + 2 * n) =
        T_inv * (((2 * s + 2 * n : ℤ) : κ)) * y j := by
      dsimp [Dt, y]
      have hcm := coeff_mul_at_sum_orderTop hτ_ge_k (orderTop_derivLaurent_ge _ (hXM_ge j hj))
      rw [show (k + (2 * s + 2 * n - 1) : ℤ) = s + 2 * n by omega,
          coeff_derivLaurent, sub_add_cancel] at hcm
      rw [hcm]; ring
    have hdXP_c : (Dt (X_P j)).coeff (-s - 2 * n) =
        T_inv * (((-2 * n : ℤ) : κ)) * (R.qP j).coeff (-n) := by
      dsimp [Dt]
      have hcm := coeff_mul_at_sum_orderTop hτ_ge_k (orderTop_derivLaurent_ge _ (hXP_ge j hj).1)
      rw [show (k + (-2 * n - 1) : ℤ) = -s - 2 * n by omega,
          coeff_derivLaurent, sub_add_cancel, (hXP_ge j hj).2] at hcm
      rw [hcm]; ring
    rw [HahnSeries.coeff_sub]
    have h1 : (X_P j * Dt (X_M j)).coeff s =
        (R.qP j).coeff (-n) * (T_inv * (((2 * s + 2 * n : ℤ) : κ)) * y j) := by
      have hcm := coeff_mul_at_sum_orderTop (hXP_ge j hj).1 hdXM_ge
      rw [show (-2 * n + (s + 2 * n) : ℤ) = s by omega, (hXP_ge j hj).2, hdXM_c] at hcm
      exact hcm
    have h2 : (X_M j * Dt (X_P j)).coeff s =
        y j * (T_inv * (((-2 * n : ℤ) : κ)) * (R.qP j).coeff (-n)) := by
      have hcm := coeff_mul_at_sum_orderTop (hXM_ge j hj) hdXP_ge
      rw [show ((2 * s + 2 * n) + (-s - 2 * n) : ℤ) = s by omega, hdXP_c] at hcm
      exact hcm
    rw [h1, h2]; push_cast; ring
  have hc_ang := congrArg (fun f : LaurentSeries κ => f.coeff s) hAng_Q
  rw [hAng_rhs_s, HahnSeries.coeff_add, hAng_ext_s, add_zero,
      HahnSeries.coeff_add, HahnSeries.coeff_add,
      hAng_tri_j 0 (by simp), hAng_tri_j 1 (by simp), hAng_tri_j 2 (by simp)] at hc_ang
  have hprod_0 : T_inv * (((2 * s + 4 * n : ℤ) : κ)) * B = 0 := by
    rw [hB_def]; linear_combination hc_ang
  exact mul_ne_zero (mul_ne_zero hT_ne (Int.cast_ne_zero.mpr (by omega))) hB_ne_zero hprod_0

/-- Exclude ANY 3-maximal-pole configuration with max zero order `s ≥ 1` (`0 sorry`). -/
theorem exclude_three_max_poles
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hpole_cnt : maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = -n)) = 3)
    (hzero_cnt : 2 ≤ maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s))) :
    False := by
  let zmask : Fin 6 → Bool := fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s)
  obtain ⟨σ, hσ⟩ := exists_perm_of_maskCount_eq_three hpole_cnt
  let C' := C.perm σ
  have hmin' : ∀ a b : Fin 4, a ≠ b → -n ≤ (C'.dM a b).order :=
    fun a b hab => hmin (σ a) (σ b) (σ.injective.ne hab)
  have hmax' : ∀ a b : Fin 4, a ≠ b → (C'.dM a b).order ≤ s :=
    fun a b hab => hmax (σ a) (σ b) (σ.injective.ne hab)
  have hZ_iff : ∀ e : Fin 6,
      (((C'.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n) ≠ 0) ↔
        (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n := by
    intro e
    have hne := sqDistPair_fst_ne_snd e
    constructor
    · intro hnz
      by_contra hne_n
      have hgt : -n < (C'.dM (sqDistPair e).1 (sqDistPair e).2).order :=
        lt_of_le_of_ne (hmin' _ _ hne) (Ne.symm hne_n)
      refine hnz (HahnSeries.coeff_eq_zero_of_lt_orderTop ?_)
      rw [sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (C'.dM_ne_zero hne), ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    · intro heq
      have hge : ((-n : ℤ) : WithTop ℤ) ≤ (C'.dM (sqDistPair e).1 (sqDistPair e).2).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C'.dM_ne_zero hne), heq]
      rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hge hge]
      have hc : (C'.dM (sqDistPair e).1 (sqDistPair e).2).coeff (-n) ≠ 0 := by
        rw [← heq]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C'.dM_ne_zero hne)
      exact mul_ne_zero hc hc
  rcases hσ with hσ_tri | hσ_path | hσ_star
  · have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) =
          decide (e = 0 ∨ e = 1 ∨ e = 3) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_tri e)
    have hp0 : (C'.dM 0 1).order = -n := of_decide_eq_true (hp' 0)
    obtain ⟨hPR, hMR⟩ := C'.reorient_orderTop_ge_neg_maxPole (by decide : (0 : Fin 4) ≠ 1) hn
      hmin' hp0
    obtain ⟨_, _, _, _, hZ_sum, hZ_gram⟩ :=
      (C'.reorient (by decide : (0 : Fin 4) ≠ 1)).leading_pole_invariants hn hPR hMR
    exact (three_max_poles_not_triangle_or_path hZ_sum hZ_gram).1
      ⟨(hZ_iff 0).mpr hp0,
       (hZ_iff 1).mpr (of_decide_eq_true (hp' 1)),
       (hZ_iff 3).mpr (of_decide_eq_true (hp' 3)),
       not_not.mp ((hZ_iff 2).not.mpr (of_decide_eq_false (hp' 2))),
       not_not.mp ((hZ_iff 4).not.mpr (of_decide_eq_false (hp' 4))),
       not_not.mp ((hZ_iff 5).not.mpr (of_decide_eq_false (hp' 5)))⟩
  · have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) =
          decide (e = 1 ∨ e = 2 ∨ e = 4) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_path e)
    have hp1 : (C'.dM 0 2).order = -n := of_decide_eq_true (hp' 1)
    obtain ⟨hPR, hMR⟩ := C'.reorient_orderTop_ge_neg_maxPole (by decide : (0 : Fin 4) ≠ 2) hn
      hmin' hp1
    obtain ⟨_, _, _, _, hZ_sum, hZ_gram⟩ :=
      (C'.reorient (by decide : (0 : Fin 4) ≠ 2)).leading_pole_invariants hn hPR hMR
    exact (three_max_poles_not_triangle_or_path hZ_sum hZ_gram).2
      ⟨(hZ_iff 1).mpr hp1,
       (hZ_iff 2).mpr (of_decide_eq_true (hp' 2)),
       (hZ_iff 4).mpr (of_decide_eq_true (hp' 4)),
       not_not.mp ((hZ_iff 0).not.mpr (of_decide_eq_false (hp' 0))),
       not_not.mp ((hZ_iff 3).not.mpr (of_decide_eq_false (hp' 3))),
       not_not.mp ((hZ_iff 5).not.mpr (of_decide_eq_false (hp' 5)))⟩
  · have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) =
          decide (e = 2 ∨ e = 4 ∨ e = 5) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_star e)
    have hn0 : -n < (C'.dM 0 1).order :=
      lt_of_le_of_ne (hmin' 0 1 (by decide)) (Ne.symm (of_decide_eq_false (hp' 0)))
    have hn1 : -n < (C'.dM 0 2).order :=
      lt_of_le_of_ne (hmin' 0 2 (by decide)) (Ne.symm (of_decide_eq_false (hp' 1)))
    have hn3 : -n < (C'.dM 1 2).order :=
      lt_of_le_of_ne (hmin' 1 2 (by decide)) (Ne.symm (of_decide_eq_false (hp' 3)))
    have hp2 : (C'.dM 0 3).order = -n := of_decide_eq_true (hp' 2)
    have hp4 : (C'.dM 1 3).order = -n := of_decide_eq_true (hp' 4)
    have hp5 : (C'.dM 2 3).order = -n := of_decide_eq_true (hp' 5)
    have hz_cnt' : 2 ≤ maskCount (fun e =>
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) := by
      have heq : (fun e => decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s)) =
          permEdgeMask σ zmask := funext (C.perm_order_mask_eq σ s)
      rw [heq, maskCount_permEdgeMask]; exact hzero_cnt
    exact C'.exclude_three_max_poles_star hn hs hmin' hmax' hn0 hn1 hn3 hp2 hp4 hp5 hz_cnt'

/-- **Main Section 8.2 Theorem (`saari_equal_mass.tex:4750–5135`, `0 sorry`):**
At any shape-infinity place (where at least one signed distance has negative Laurent order),
NO signed distance can vanish (`(C.dM (sqDistPair e).1 (sqDistPair e).2).order ≤ 0` for all `e : Fin 6`). -/
theorem no_distance_zeros_at_shape_infinity
    (h_inf : ∃ e : Fin 6, (C.dM (sqDistPair e).1 (sqDistPair e).2).order < 0) :
    ∀ e : Fin 6, (C.dM (sqDistPair e).1 (sqDistPair e).2).order ≤ 0 := by
  intro e_pos
  by_contra hgt0
  push Not at hgt0
  obtain ⟨e_neg, he_neg⟩ := h_inf
  obtain ⟨e_min, _, hmin_e⟩ := Finset.exists_min_image Finset.univ
    (fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order) ⟨0, Finset.mem_univ 0⟩
  obtain ⟨e_max, _, hmax_e⟩ := Finset.exists_max_image Finset.univ
    (fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order) ⟨0, Finset.mem_univ 0⟩
  let n : ℤ := -(C.dM (sqDistPair e_min).1 (sqDistPair e_min).2).order
  let s : ℤ := (C.dM (sqDistPair e_max).1 (sqDistPair e_max).2).order
  have he_min_ord : (C.dM (sqDistPair e_min).1 (sqDistPair e_min).2).order = -n := by dsimp [n]; omega
  have he_max_ord : (C.dM (sqDistPair e_max).1 (sqDistPair e_max).2).order = s := rfl
  have hn : 1 ≤ n := by
    have hle := hmin_e e_neg (Finset.mem_univ _)
    dsimp [n]; omega
  have hs : 1 ≤ s := by
    have hge := hmax_e e_pos (Finset.mem_univ _)
    dsimp [s]; omega
  have hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order := by
    intro a b hab
    rw [← C.dM_sqDistPair_edgeOfPair hab, ← he_min_ord]
    exact hmin_e (edgeOfPair a b) (Finset.mem_univ _)
  have hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s := by
    intro a b hab
    rw [← C.dM_sqDistPair_edgeOfPair hab]
    exact hmax_e (edgeOfPair a b) (Finset.mem_univ _)
  let pmask : Fin 6 → Bool := fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = -n)
  let zmask : Fin 6 → Bool := fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s)
  -- `2 ≤ maskCount zmask`:
  have hz_cnt : 2 ≤ maskCount zmask := by
    have hsum0 := C.sum_inv_leading_max_zero_eq_zero hs (fun e => hmax_e e (Finset.mem_univ _))
    let S_z := Finset.univ.filter
      (fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s)
    have hcard_eq : maskCount zmask = S_z.card := by
      apply congrArg Finset.card
      ext e; simp [zmask, S_z]
    rw [hcard_eq]
    have hmem_max : e_max ∈ S_z := by
      simp only [S_z, Finset.mem_filter, Finset.mem_univ, true_and, he_max_ord]
    have hpos : 1 ≤ S_z.card := Finset.card_pos.mpr ⟨e_max, hmem_max⟩
    by_contra hlt2
    have hc1 : S_z.card = 1 := by omega
    obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hc1
    change (∑ e ∈ S_z, ((C.dM (sqDistPair e).1 (sqDistPair e).2).coeff s)⁻¹) = 0 at hsum0
    rw [he1] at hmem_max hsum0
    simp only [Finset.mem_singleton] at hmem_max
    subst hmem_max
    rw [Finset.sum_singleton] at hsum0
    have hc_ne : (C.dM (sqDistPair e_max).1 (sqDistPair e_max).2).coeff s ≠ 0 := by
      rw [← he_max_ord]
      exact HahnSeries.coeff_order_eq_zero.not.mpr
        (C.dM_ne_zero (sqDistPair_fst_ne_snd e_max))
    exact inv_ne_zero hc_ne hsum0
  -- `2 ≤ maskCount pmask`:
  have hp_cnt_ge : 2 ≤ maskCount pmask := by
    obtain ⟨hPR, hMR⟩ := C.reorient_orderTop_ge_neg_maxPole (sqDistPair_fst_ne_snd e_min) hn
      hmin he_min_ord
    obtain ⟨_, _, _, _, hZ_sum, _⟩ :=
      (C.reorient (sqDistPair_fst_ne_snd e_min)).leading_pole_invariants hn hPR hMR
    let S_p := Finset.univ.filter (fun e : Fin 6 => pmask e = true)
    have hmem_min : e_min ∈ S_p := by
      simp only [S_p, pmask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff,
        he_min_ord]
    have hpos : 1 ≤ S_p.card := Finset.card_pos.mpr ⟨e_min, hmem_min⟩
    change 2 ≤ S_p.card
    by_contra hlt2
    have hc1 : S_p.card = 1 := by omega
    obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hc1
    have he1_eq : e_min = e1 := Finset.mem_singleton.mp (he1 ▸ hmem_min)
    subst he1_eq
    have hZ_other0 : ∀ e : Fin 6, e ≠ e_min →
        ((C.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n) = 0 := by
      intro e he_ne
      have hnot_mem : e ∉ S_p := by rw [he1, Finset.mem_singleton]; exact he_ne
      simp only [S_p, pmask, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_iff] at hnot_mem
      have hgt : -n < (C.dM (sqDistPair e).1 (sqDistPair e).2).order :=
        lt_of_le_of_ne (hmin _ _ (sqDistPair_fst_ne_snd e)) (Ne.symm hnot_mem)
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
      rw [sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (sqDistPair_fst_ne_snd e)),
          ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    have hZ_min0 : ((C.dM (sqDistPair e_min).1 (sqDistPair e_min).2) ^ 2).coeff (-2 * n) = 0 := by
      change (∑ e : Fin 6, ((C.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n)) = 0
        at hZ_sum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_min),
          Finset.sum_eq_zero (fun e he => hZ_other0 e (Finset.ne_of_mem_erase he)),
          add_zero] at hZ_sum
      exact hZ_sum
    have hd_ge : ((-n : ℤ) : WithTop ℤ) ≤
        (C.dM (sqDistPair e_min).1 (sqDistPair e_min).2).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (sqDistPair_fst_ne_snd e_min)),
          he_min_ord]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge] at hZ_min0
    have hc_ne : (C.dM (sqDistPair e_min).1 (sqDistPair e_min).2).coeff (-n) ≠ 0 := by
      rw [← he_min_ord]
      exact HahnSeries.coeff_order_eq_zero.not.mpr
        (C.dM_ne_zero (sqDistPair_fst_ne_snd e_min))
    exact mul_ne_zero hc_ne hc_ne hZ_min0
  -- `maskCount pmask + maskCount zmask ≤ 6`:
  have hpz_le : maskCount pmask + maskCount zmask ≤ 6 := by
    dsimp [maskCount]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hle1 : ∀ e ∈ (Finset.univ : Finset (Fin 6)),
        (if pmask e = true then 1 else 0) + (if zmask e = true then 1 else 0) ≤ 1 := by
      intro e _
      by_cases hp_e : pmask e = true
      · have ho : (C.dM (sqDistPair e).1 (sqDistPair e).2).order = -n := of_decide_eq_true hp_e
        have hz_f : zmask e = false := decide_eq_false (by omega)
        simp [hp_e, hz_f]
      · cases zmask e <;> simp [hp_e]
    exact le_trans (Finset.sum_le_sum hle1) (by simp)
  have hp_cases : maskCount pmask = 2 ∨ maskCount pmask = 3 ∨ maskCount pmask = 4 := by omega
  rcases hp_cases with hp2 | hp3 | hp4
  · exact C.exclude_two_max_poles hn hs hmin hmax hp2 hz_cnt
  · exact C.exclude_three_max_poles hn hs hmin hmax hp3 hz_cnt
  · exact C.exclude_four_max_poles hn hs hmin hmax hp4 hz_cnt

end CovariantCircularArc

/-- **Section 8.2 Theorem for `LaurentPhaseArc κ` (`0 sorry`):**
at any shape-infinity place (`∃ e, (A.d e).order < 0`), no distance vanishes (`∀ e, (A.d e).order ≤ 0`),
and consequently every reciprocal `A.r e` is holomorphic (`0 ≤ (A.r e).orderTop`). -/
theorem LaurentPhaseArc.no_distance_zeros_at_shape_infinity
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ)
    (h_inf : ∃ e : Fin 6, (A.d e).order < 0) :
    (∀ e : Fin 6, (A.d e).order ≤ 0) ∧
    (∀ e : Fin 6, ((0 : ℤ) : WithTop ℤ) ≤ (A.r e).orderTop) := by
  have hd_eq : ∀ e : Fin 6,
      (A.toCovariant.dM (sqDistPair e).1 (sqDistPair e).2) = A.d e := by
    intro e; fin_cases e <;> rfl
  obtain ⟨e0, he0⟩ := h_inf
  have hle := A.toCovariant.no_distance_zeros_at_shape_infinity ⟨e0, by rwa [hd_eq e0]⟩
  have hd_le : ∀ e : Fin 6, (A.d e).order ≤ 0 := fun e => by rw [← hd_eq e]; exact hle e
  refine ⟨hd_le, fun e => ?_⟩
  have hr_eq : A.toCovariant.rM (sqDistPair e).1 (sqDistPair e).2 = A.r e := by
    fin_cases e <;> rfl
  have hne := sqDistPair_fst_ne_snd e
  obtain ⟨hr_ord, _⟩ := A.toCovariant.order_rM hne
  rw [hd_eq e, hr_eq] at hr_ord
  have hr_ne : A.r e ≠ 0 := by rw [← hr_eq]; exact A.toCovariant.rM_ne_zero hne
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr_ne, hr_ord, WithTop.coe_le_coe]
  have h := hd_le e
  omega

end Saari.EqualMass
