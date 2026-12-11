import Saari.EqualMassDimOne.ThreeFive

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d = 1 & 2`): Exclusion of `4` Vanishing Distances & Master `≥ 3`-Zero Classification (`0 sorry`)

Polymorphic over `{κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]`, proving:
1. **`FiniteInertialLaurentModel.no_four_zeros` (`0 sorry`):**
   Complete formalization of `saari_equal_mass.tex` Section 7.2 (`lines 3768–4019`), ruling out
   all 4-edge finite-time collision configurations (both `1`-true-pair and distinct-limit attached
   triangles across unequal orders, `q = p`, `p = 1` with `q = 1/2` and `q = 3/5`, `p > 4/3` with
   `q = p/3`, and `p = 4/3` with `q = 4/9` via the constant chiral pairing `∑ qM_i Dt qP_i`).
2. **`FiniteInertialLaurentModel.three_or_more_zeros_classification` (`0 sorry`):**
   Combines `maskCount_le_six`, `no_six_zeros`, `no_five_zeros`, `no_four_zeros`, and
   `three_zeros_true_triple_or_half_nontrue_triangle` so any finite-shape model with `≥ 3`
   vanishing distances reduces to either a `k = 1` Normalized True Triple (`M0.m_t = 3`) or a
   `k = 1` Normalized Order-`1/2` Nontrue Triangle (`M0.m_t = 2`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

@[simp] private lemma edgeOfPair_01' : edgeOfPair 0 1 = 0 := rfl
@[simp] private lemma edgeOfPair_10' : edgeOfPair 1 0 = 0 := rfl
@[simp] private lemma edgeOfPair_02' : edgeOfPair 0 2 = 1 := rfl
@[simp] private lemma edgeOfPair_20' : edgeOfPair 2 0 = 1 := rfl
@[simp] private lemma edgeOfPair_03' : edgeOfPair 0 3 = 2 := rfl
@[simp] private lemma edgeOfPair_30' : edgeOfPair 3 0 = 2 := rfl
@[simp] private lemma edgeOfPair_12' : edgeOfPair 1 2 = 3 := rfl
@[simp] private lemma edgeOfPair_21' : edgeOfPair 2 1 = 3 := rfl
@[simp] private lemma edgeOfPair_13' : edgeOfPair 1 3 = 4 := rfl
@[simp] private lemma edgeOfPair_31' : edgeOfPair 3 1 = 4 := rfl
@[simp] private lemma edgeOfPair_23' : edgeOfPair 2 3 = 5 := rfl
@[simp] private lemma edgeOfPair_32' : edgeOfPair 3 2 = 5 := rfl

/-! ## 1. Shared Algebraic, Taylor-Difference, & Normalized-Time Helpers (`0 sorry`) -/

/-- Pairwise difference of reciprocal square roots and inverse cubes at order `h ≥ 1`:
if `(1 + δA) * (1 + ρA)^2 = 1` and `(1 + δB) * (1 + ρB)^2 = 1` with `1 ≤ δA, δB, ρA, ρB` orders
and `h ≤ (δB - δA).orderTop`, then `h ≤ (ρB - ρA).orderTop` with coeff `-(1/2) * (δB - δA).coeff h`
and `h ≤ ((1 + ρB)^3 - (1 + ρA)^3).orderTop` with coeff `-(3/2) * (δB - δA).coeff h` (`0 sorry`). -/
lemma diff_inv_sqrt_cube_at_order {κ : Type*} [Field κ] [CharZero κ]
    {δA ρA δB ρB : LaurentSeries κ} {h : ℤ} (_hh : 1 ≤ h)
    (hρA1 : ((1 : ℤ) : WithTop ℤ) ≤ ρA.orderTop)
    (hρB1 : ((1 : ℤ) : WithTop ℤ) ≤ ρB.orderTop)
    (hrelA : (1 + δA) * (1 + ρA) ^ 2 = 1)
    (hrelB : (1 + δB) * (1 + ρB) ^ 2 = 1)
    (hdiff : ((h : ℤ) : WithTop ℤ) ≤ (δB - δA).orderTop) :
    (((h : ℤ) : WithTop ℤ) ≤ (ρB - ρA).orderTop) ∧
    (ρB - ρA).coeff h = -(2 : κ)⁻¹ * (δB - δA).coeff h ∧
    (((h : ℤ) : WithTop ℤ) ≤ ((1 + ρB) ^ 3 - (1 + ρA) ^ 3).orderTop) ∧
    ((1 + ρB) ^ 3 - (1 + ρA) ^ 3).coeff h = -(3 : κ) * (2 : κ)⁻¹ * (δB - δA).coeff h := by
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
  have h2_nn : ((0 : ℤ) : WithTop ℤ) ≤ (2 : LaurentSeries κ).orderTop := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]; exact orderTop_C_nonneg 2
  have hρA_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρA.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρA1
  have hρB_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρB.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρB1
  have hρA_c0 : ρA.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρA1)
  have hρB_c0 : ρB.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρB1)
  have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  have h2_c0 : (2 : LaurentSeries κ).coeff 0 = 2 := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  let S2 : LaurentSeries κ := 2 + ρA + ρB
  have hS2_nn : ((0 : ℤ) : WithTop ℤ) ≤ S2.orderTop :=
    orderTop_add_ge (orderTop_add_ge h2_nn hρA_nn) hρB_nn
  have hS2_c0 : S2.coeff 0 = 2 := by
    dsimp only [S2]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, h2_c0, hρA_c0, hρB_c0, add_zero, add_zero]
  obtain ⟨hS2_ne, hS2_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨hS2_nn, by rw [hS2_c0]; norm_num⟩
  let P2 : LaurentSeries κ := (1 + ρA) ^ 2 * (1 + ρB) ^ 2
  have h1A_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρA).orderTop := orderTop_add_ge h1_nn hρA_nn
  have h1B_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρB).orderTop := orderTop_add_ge h1_nn hρB_nn
  have h1A_c0 : (1 + ρA).coeff 0 = 1 := by rw [HahnSeries.coeff_add, h1_c0, hρA_c0, add_zero]
  have h1B_c0 : (1 + ρB).coeff 0 = 1 := by rw [HahnSeries.coeff_add, h1_c0, hρB_c0, add_zero]
  have h1A2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρA) ^ 2).orderTop := by
    rw [sq]; exact orderTop_mul_ge h1A_nn h1A_nn
  have h1B2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρB) ^ 2).orderTop := by
    rw [sq]; exact orderTop_mul_ge h1B_nn h1B_nn
  have h1A2_c0 : ((1 + ρA) ^ 2).coeff 0 = 1 := by
    have hc := coeff_mul_at_sum_orderTop h1A_nn h1A_nn
    rw [← sq, add_zero, h1A_c0, mul_one] at hc; exact hc
  have h1B2_c0 : ((1 + ρB) ^ 2).coeff 0 = 1 := by
    have hc := coeff_mul_at_sum_orderTop h1B_nn h1B_nn
    rw [← sq, add_zero, h1B_c0, mul_one] at hc; exact hc
  have hP2_nn : ((0 : ℤ) : WithTop ℤ) ≤ P2.orderTop := orderTop_mul_ge h1A2_nn h1B2_nn
  have hP2_c0 : P2.coeff 0 = 1 := by
    have hc := coeff_mul_at_sum_orderTop h1A2_nn h1B2_nn
    rw [add_zero, h1A2_c0, h1B2_c0, mul_one] at hc; exact hc
  let R : LaurentSeries κ := -(δB - δA) * P2
  have hR_ge : ((h : ℤ) : WithTop ℤ) ≤ R.orderTop := by
    dsimp only [R]
    rw [orderTop_neg_mul_eq, show (h : ℤ) = h + 0 by omega]
    exact orderTop_mul_ge hdiff hP2_nn
  have hR_c : R.coeff h = -(δB - δA).coeff h := by
    dsimp only [R]
    rw [coeff_neg_mul]
    have hc := coeff_mul_at_sum_orderTop hdiff hP2_nn
    rw [add_zero, hP2_c0, mul_one] at hc; rw [hc]
  have hmul_eq : S2 * (ρB - ρA) = R := by
    dsimp only [S2, P2, R]
    linear_combination (1 + ρA) ^ 2 * hrelB - (1 + ρB) ^ 2 * hrelA
  obtain ⟨hρ_ge, hρ_c⟩ := orderTop_and_coeff_of_mul_eq hS2_ne hS2_ord hR_ge hmul_eq
  rw [sub_zero] at hρ_ge hρ_c
  rw [hR_c, hS2_c0] at hρ_c
  have hρ_c' : (ρB - ρA).coeff h = -(2 : κ)⁻¹ * (δB - δA).coeff h := by
    rw [hρ_c]; ring
  let Q3 : LaurentSeries κ := (1 + ρB) ^ 2 + (1 + ρB) * (1 + ρA) + (1 + ρA) ^ 2
  have h1BA_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρB) * (1 + ρA)).orderTop :=
    orderTop_mul_ge h1B_nn h1A_nn
  have h1BA_c0 : ((1 + ρB) * (1 + ρA)).coeff 0 = 1 := by
    have hc := coeff_mul_at_sum_orderTop h1B_nn h1A_nn
    rw [add_zero, h1B_c0, h1A_c0, mul_one] at hc; exact hc
  have hQ3_nn : ((0 : ℤ) : WithTop ℤ) ≤ Q3.orderTop :=
    orderTop_add_ge (orderTop_add_ge h1B2_nn h1BA_nn) h1A2_nn
  have hQ3_c0 : Q3.coeff 0 = 3 := by
    dsimp only [Q3]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, h1B2_c0, h1BA_c0, h1A2_c0]; norm_num
  have hcube_fac : (1 + ρB) ^ 3 - (1 + ρA) ^ 3 = (ρB - ρA) * Q3 := by
    dsimp only [Q3]; ring
  refine ⟨hρ_ge, hρ_c', ?_, ?_⟩
  · rw [hcube_fac, show (h : ℤ) = h + 0 by omega]
    exact orderTop_mul_ge hρ_ge hQ3_nn
  · rw [hcube_fac]
    have hc := coeff_mul_at_sum_orderTop hρ_ge hQ3_nn
    rw [add_zero, hρ_c', hQ3_c0] at hc
    rw [hc]; ring

/-- Center-of-mass algebraic decomposition for `4` bodies: whenever `∑ y = 0` and `∑ x' = 0`,
`3 * ∑_{i=0}^3 y_i * x'_i = 4 * y_3 * x'_3 + triIP (y_1 - y_0) (y_2 - y_0) (x'_1 - x'_0) (x'_2 - x'_0)`
(`0 sorry`). -/
lemma three_mul_sum_center_decomp {R : Type*} [CommRing R]
    (y x' : Fin 4 → R) (hy : (∑ i : Fin 4, y i) = 0) (hx' : (∑ i : Fin 4, x' i) = 0) :
    3 * (∑ i : Fin 4, y i * x' i) =
      4 * y 3 * x' 3 + triIP (y 1 - y 0) (y 2 - y 0) (x' 1 - x' 0) (x' 2 - x' 0) := by
  rw [Fin.sum_univ_four] at hy hx' ⊢
  dsimp only [triIP]
  linear_combination (y 0 + y 1 + y 2) * hx' - x' 3 * hy

/-- Expresses `4 * q 3` in terms of `w = q 3 - q 2`, `v = q 2 - q 0`, `u = q 1 - q 0` when `∑ q = 0`
(`0 sorry`). -/
lemma four_mul_q3_eq_rel {R : Type*} [CommRing R]
    (q : Fin 4 → R) (hq : (∑ i : Fin 4, q i) = 0) :
    4 * q 3 = 3 * (q 3 - q 2) + 2 * (q 2 - q 0) - (q 1 - q 0) := by
  rw [Fin.sum_univ_four] at hq
  linear_combination hq

namespace FiniteInertialLaurentModel

section Helpers

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Under `M.IsNormalizedTime`, any lower bound `E ≤ (M.Dt (M.Dt f)).orderTop` forces `f.coeff j = 0`
for all `j < E + 2 * M.m_t` with `j ≠ 0` and `j ≠ M.m_t` (`0 sorry`). -/
lemma IsNormalizedTime.coeff_eq_zero_of_lt_Dt_sq_orderTop {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ} {E j : ℤ}
    (hE : ((E : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop)
    (hj : j < E + 2 * M.m_t) (hj0 : j ≠ 0) (hj_mt : j ≠ M.m_t) :
    f.coeff j = 0 := by
  have hmt_pos : 1 ≤ M.m_t := M.m_t_ge_one
  have hc0 : (M.Dt (M.Dt f)).coeff (j - 2 * M.m_t) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : j - 2 * M.m_t < E)).trans_le hE)
  rw [hnorm.coeff_Dt_sq f (j - 2 * M.m_t),
      show (j - 2 * M.m_t + 2 * M.m_t : ℤ) = j by omega,
      show (j - 2 * M.m_t + M.m_t : ℤ) = j - M.m_t by omega] at hc0
  exact (mul_eq_zero.mp hc0).resolve_left
    (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
        (Int.cast_ne_zero.mpr hj0))
      (Int.cast_ne_zero.mpr (by omega)))

/-- Under `M.IsNormalizedTime`, if `0 ≤ f.orderTop` and `E ≤ (M.Dt (M.Dt f)).orderTop`, then
`min M.m_t (E + 2 * M.m_t) ≤ (f - HahnSeries.C (f.coeff 0)).orderTop` (`0 sorry`). -/
lemma IsNormalizedTime.orderTop_sub_C_of_Dt_sq_ge {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ} {E : ℤ}
    (hf0 : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hE : ((E : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) :
    (((min M.m_t (E + 2 * M.m_t) : ℤ) : WithTop ℤ) ≤
      (f - HahnSeries.C (f.coeff 0)).orderTop) := by
  rw [le_orderTop_iff_coeff_eq_zero]
  intro j hj
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
  by_cases hj_neg : j < 0
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le hf0),
        HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  · by_cases hj0 : j = 0
    · subst hj0; rw [HahnSeries.coeff_single_same, sub_self]
    · have hj_lt_mt : j < M.m_t := lt_of_lt_of_le hj (min_le_left _ _)
      have hj_lt_E : j < E + 2 * M.m_t := lt_of_lt_of_le hj (min_le_right _ _)
      rw [hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hE hj_lt_E hj0 (by omega),
          HahnSeries.coeff_single_of_ne hj0, sub_zero]

/-- Constancy of the chiral pairing `∑_{i=0}^3 M.qM i * M.Dt (M.qP i) = HahnSeries.C cL`
from unit inertia `∑ qP_i * qM_i = 1` and constant angular momentum `M.hAngMom` (`0 sorry`). -/
lemma sum_qM_mul_Dt_qP_eq_C (M : FiniteInertialLaurentModel κ) :
    ∃ cL : κ, (∑ i : Fin 4, M.qM i * M.Dt (M.qP i)) = HahnSeries.C cL := by
  have hIn := congrArg M.Dt M.sum_qP_mul_qM_eq_one
  rw [M.Dt_one, Fin.sum_univ_four, M.Dt_add, M.Dt_add, M.Dt_add,
      M.Dt_mul, M.Dt_mul, M.Dt_mul, M.Dt_mul] at hIn
  have hAM : (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))) =
      -2 * HahnSeries.C (algebraMap ℂ κ Complex.I) *
        HahnSeries.C (algebraMap ℂ κ (M.L0 : ℂ)) := M.hAngMom
  rw [Fin.sum_univ_four] at hAM
  refine ⟨algebraMap ℂ κ Complex.I * algebraMap ℂ κ (M.L0 : ℂ), ?_⟩
  rw [Fin.sum_univ_four]
  have hsum2 : (2 : LaurentSeries κ) *
      (M.qM 0 * M.Dt (M.qP 0) + M.qM 1 * M.Dt (M.qP 1) +
        M.qM 2 * M.Dt (M.qP 2) + M.qM 3 * M.Dt (M.qP 3)) =
      2 * HahnSeries.C (algebraMap ℂ κ Complex.I * algebraMap ℂ κ (M.L0 : ℂ)) := by
    rw [map_mul (HahnSeries.C : κ →+* LaurentSeries κ)]
    linear_combination hIn - hAM
  have h2_ne : (2 : LaurentSeries κ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff 0) h0
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
        HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    norm_num at hc
  exact mul_left_cancel₀ h2_ne hsum2

/-- Unpacks `+` and `-` Newton equations on attached-triangle `{0, 1, 3, 5}` when exterior edges
`2 = (0, 3)` and `4 = (1, 3)` have order `0` (`0 sorry`). -/
private lemma att_newton_split_pm (M : FiniteInertialLaurentModel κ)
    (hn2 : (M.d 2).order = 0) (hn4 : (M.d 4).order = 0) :
    ∃ EuP EvP Ev3P EwP E3P EuM EvM Ev3M EwM E3M : LaurentSeries κ,
      (((0 : ℤ) : WithTop ℤ) ≤ EuP.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EvP.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ Ev3P.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EwP.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ E3P.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EuM.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EvM.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ Ev3M.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EwM.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ E3M.orderTop) ∧
      (M.Dt (M.Dt (M.qP 1 - M.qP 0)) =
        -2 * (M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) +
          (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) + EuP ∧
       M.Dt (M.Dt (M.qP 2 - M.qP 0)) =
        -(M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - 2 * (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) -
          (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) + (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + EvP ∧
       M.Dt (M.Dt (M.qP 2 - M.qP 1)) =
        (M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) -
          2 * (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) + (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + Ev3P ∧
       M.Dt (M.Dt (M.qP 3 - M.qP 2)) =
        (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) -
          2 * (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + EwP ∧
       M.Dt (M.Dt (M.qP 3)) = -(M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + E3P) ∧
      (M.Dt (M.Dt (M.qM 1 - M.qM 0)) =
        -2 * (M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) +
          (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) + EuM ∧
       M.Dt (M.Dt (M.qM 2 - M.qM 0)) =
        -(M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - 2 * (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) -
          (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + EvM ∧
       M.Dt (M.Dt (M.qM 2 - M.qM 1)) =
        (M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) -
          2 * (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + Ev3M ∧
       M.Dt (M.Dt (M.qM 3 - M.qM 2)) =
        (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
          2 * (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + EwM ∧
       M.Dt (M.Dt (M.qM 3)) = -(M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + E3M) := by
  have hr_ext_nn : ∀ e ∈ ({2, 4} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := by
    intro e he
    have he0 : (M.d e).order = 0 := by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hn2
      · rcases Finset.mem_singleton.mp he with rfl; exact hn4
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, he0, neg_zero]
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev Ev3 Ew E3 : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev3.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ew.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ E3.orderTop) ∧
        (M.Dt (M.Dt (q 1 - q 0)) =
          -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
            (M.r 3) ^ 3 * (q 2 - q 1) + Eu ∧
         M.Dt (M.Dt (q 2 - q 0)) =
          -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) -
            (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 5) ^ 3 * (q 3 - q 2) + Ev ∧
         M.Dt (M.Dt (q 2 - q 1)) =
          (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) -
            2 * (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 5) ^ 3 * (q 3 - q 2) + Ev3 ∧
         M.Dt (M.Dt (q 3 - q 2)) =
          (M.r 1) ^ 3 * (q 2 - q 0) + (M.r 3) ^ 3 * (q 2 - q 1) -
            2 * (M.r 5) ^ 3 * (q 3 - q 2) + Ew ∧
         M.Dt (M.Dt (q 3)) = -(M.r 5) ^ 3 * (q 3 - q 2) + E3) := by
    intro q hq hNw
    have h0 := hNw 0; have h1 := hNw 1; have h2 := hNw 2; have h3 := hNw 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01', edgeOfPair_10', edgeOfPair_02', edgeOfPair_20', edgeOfPair_03',
      edgeOfPair_30', edgeOfPair_12', edgeOfPair_21', edgeOfPair_13', edgeOfPair_31',
      edgeOfPair_23', edgeOfPair_32'] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 4} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_ext_nn e he) (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0),
      -(M.r 2) ^ 3 * (q 3 - q 0),
      -(M.r 4) ^ 3 * (q 3 - q 1),
      (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3),
      (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3),
      orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 2 (by decide) 3 0),
      by rw [orderTop_neg_mul_eq]; exact hterm 2 (by decide) 3 0,
      by rw [orderTop_neg_mul_eq]; exact hterm 4 (by decide) 3 1,
      orderTop_add_ge (hterm 2 (by decide) 0 3) (hterm 4 (by decide) 1 3),
      orderTop_add_ge (hterm 2 (by decide) 0 3) (hterm 4 (by decide) 1 3),
      ⟨by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
       by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring,
       by rw [M.Dt_sub, M.Dt_sub, h2, h1]; ring,
       by rw [M.Dt_sub, M.Dt_sub, h3, h2]; ring,
       by rw [h3]; ring⟩⟩
  obtain ⟨EuP, EvP, Ev3P, EwP, E3P, g1, g2, g3, g4, g5, hP⟩ :=
    hNewt M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨EuM, EvM, Ev3M, EwM, E3M, m1, m2, m3, m4, m5, hM⟩ :=
    hNewt M.qM M.qM_orderTop_nonneg M.hNewton_minus
  exact ⟨EuP, EvP, Ev3P, EwP, E3P, EuM, EvM, Ev3M, EwM, E3M,
    g1, g2, g3, g4, g5, m1, m2, m3, m4, m5, hP, hM⟩

/-- Auxiliary exclusion of adjacent opposite-type maximal edges `1 = (0, 2)` and `5 = (2, 3)` when
`s 0, s 3 < s 1`, `s 5 = s 1`, `s 2 = s 4 = 0`, `(qP 2 - qP 0)(0) ≠ 0`, and `(qM 3 - qM 2)(0) ≠ 0`
(`0 sorry`). -/
private lemma no_adj_1_5_maximal (M : FiniteInertialLaurentModel κ)
    (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0) (hn4 : (M.d 4).order = 0)
    (hs0_lt : (M.d 0).order < (M.d 1).order)
    (hs3_lt : (M.d 3).order < (M.d 1).order)
    (hs5_eq : (M.d 5).order = (M.d 1).order)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0) : False := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hτ0 : τ 0 = 2 := by decide
  have hτ1 : τ 1 = 0 := by decide
  have hτ2 : τ 2 = 3 := by decide
  have hτ3 : τ 3 = 1 := by decide
  apply (M.perm τ).no_canonical_adj_maximal_opposite
    (by change 1 ≤ (M.d (edgeOfPair (τ 0) (τ 1))).order; rw [hτ0, hτ1]; exact hz1)
  · rfl
  · change (M.d (edgeOfPair (τ 0) (τ 2))).order = (M.d (edgeOfPair (τ 0) (τ 1))).order
    rw [hτ0, hτ1, hτ2]; exact hs5_eq
  · intro e he
    rw [M.perm_d, hτ0, hτ1, edgeOfPair_20']
    rcases Finset.mem_insert.mp he with rfl | he
    · change (M.d (edgeOfPair (τ 0) (τ 3))).order < (M.d 1).order
      rw [hτ0, hτ3, edgeOfPair_21']; exact hs3_lt
    · rcases Finset.mem_insert.mp he with rfl | he
      · change (M.d (edgeOfPair (τ 1) (τ 2))).order < (M.d 1).order
        rw [hτ1, hτ2, edgeOfPair_03', hn2]; omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · change (M.d (edgeOfPair (τ 1) (τ 3))).order < (M.d 1).order
          rw [hτ1, hτ3, edgeOfPair_01']; exact hs0_lt
        · rcases Finset.mem_singleton.mp he with rfl
          change (M.d (edgeOfPair (τ 2) (τ 3))).order < (M.d 1).order
          rw [hτ2, hτ3, edgeOfPair_31', hn4]; omega
  · refine Or.inl ⟨?_, ?_⟩
    · change (M.qP (τ 1) - M.qP (τ 0)).coeff 0 ≠ 0
      rw [hτ1, hτ0, show M.qP 0 - M.qP 2 = -(M.qP 2 - M.qP 0) by ring,
          HahnSeries.coeff_neg, neg_ne_zero]
      exact hvP0
    · change (M.qM (τ 2) - M.qM (τ 0)).coeff 0 ≠ 0
      rw [hτ2, hτ0]; exact hwM0

/-- Standard power-3 leading bound for `(M.r e)^3` (`0 sorry`). -/
private lemma r_pow3_orderTop_and_coeff (M : FiniteInertialLaurentModel κ) (e : Fin 6) :
    (((-3 * (M.d e).order : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
    ((M.r e) ^ 3).coeff (-3 * (M.d e).order) = ((M.r e).coeff (-(M.d e).order)) ^ 3 := by
  let se := (M.d e).order
  have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
  have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
    rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
  have h2c : ((M.r e) ^ 2).coeff (-2 * se) = ((M.r e).coeff (-se)) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop h1 h1
    rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
  refine ⟨?_, ?_⟩
  · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
        show (-3 * se : ℤ) = -2 * se + -se by omega]
    exact orderTop_mul_ge h2 h1
  · have hcm := coeff_mul_at_sum_orderTop h2 h1
    rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
        show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
    rw [hcm]; ring

end Helpers

/-! ## 2. Part I: Attached Triangle with a True Pair (`saari_equal_mass.tex:3978–4019`, `0 sorry`) -/

section FourZerosPartI

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

set_option maxHeartbeats 800000 in
/-- Excludes an attached triangle `{0, 1, 3, 5}` (`2, 4` order `0`, `s 3 ≤ s 1`) with a true pair on
`0 = (0, 1)` (`uP(0) = uM(0) = 0`), `vP(0) ≠ 0`, `vM(0) = 0`, `wP(0) = 0`, `wM(0) ≠ 0`
(`saari_equal_mass.tex:3978–4019`, `0 sorry`). -/
private lemma no_attached_triangle_true_pair_ord (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (hs31 : (M.d 3).order ≤ (M.d 1).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (_hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (hwP0 : (M.qP 3 - M.qP 2).coeff 0 = 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0) : False := by
  obtain ⟨EuP, EvP, Ev3P, EwP, _, EuM, EvM, Ev3M, _, _,
    hEuP, _hEvP, _hEv3P, hEwP, _, hEuM, hEvM, hEv3M, _, _,
    ⟨hNP_u, _, _, hNP_w, _⟩, ⟨hNM_u, hNM_v, hNM_v3, _, _⟩⟩ := M.att_newton_split_pm hn2 hn4
  let s0 := (M.d 0).order; let s1 := (M.d 1).order
  let s3 := (M.d 3).order; let s5 := (M.d 5).order
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let v3P := M.qP 2 - M.qP 1; let v3M := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  have hv3P_eq : v3P = vP - uP := by dsimp only [v3P, vP, uP]; ring
  have hv3M_eq : v3M = vM - uM := by dsimp only [v3M, vM, uM]; ring
  let B : κ := vP.coeff 0; let D : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 0)
  have hv3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hv3M_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3M.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  have hv3P_c0 : v3P.coeff 0 = B := by rw [hv3P_eq, HahnSeries.coeff_sub, huP0, sub_zero]
  have hv3M_c0 : v3M.coeff 0 = 0 := by rw [hv3M_eq, HahnSeries.coeff_sub, _hvM0, huM0, sub_zero]
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hv3P_ne, hv3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨hv3P_nn, by rw [hv3P_c0]; exact hvP0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hv3_prod : v3P * v3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hw_prod : wP * wM = M.ZL 5 := (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  let a := uP.order; let b := uM.order
  have ha_pos : 1 ≤ a := by
    have h := succ_le_orderTop_of_coeff_eq_zero huP_nn huP0
    dsimp only [a]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at h
  have hb_pos : 1 ≤ b := by
    have h := succ_le_orderTop_of_coeff_eq_zero huM_nn huM0
    dsimp only [b]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at h
  have hab_2s0 : a + b = 2 * s0 := by
    have ho := congrArg HahnSeries.orderTop hu_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0),
        (M.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at ho
    exact ho
  have huP_ge : ((a : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
    dsimp only [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
  have huM_ge : ((b : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
    dsimp only [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨hvM_ge, hvM_c⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hv3M_ge, hv3M_c⟩ := orderTop_and_coeff_of_mul_eq hv3P_ne hv3P_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, hwP_c⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 5)
    (by rw [mul_comm]; exact hw_prod)
  rw [sub_zero] at hvM_ge hvM_c hv3M_ge hv3M_c hwP_ge hwP_c
  let κe : Fin 6 → κ := fun e => (M.r e).coeff (-(M.d e).order)
  have hκe_ne : ∀ e : Fin 6, κe e ≠ 0 := fun e => by
    dsimp only [κe]; rw [← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have hvM_ne_c : vM.coeff (2 * s1) ≠ 0 := by
    dsimp only [s1]; rw [hvM_c, (M.order_ZL_and_coeff 1).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 1))) (inv_ne_zero hvP0)
  have hv3M_ne_c : v3M.coeff (2 * s3) ≠ 0 := by
    dsimp only [s3]; rw [hv3M_c, (M.order_ZL_and_coeff 3).2, hv3P_c0]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 3))) (inv_ne_zero hvP0)
  have hwP_ne_c : wP.coeff (2 * s5) ≠ 0 := by
    dsimp only [s5]; rw [hwP_c, (M.order_ZL_and_coeff 5).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 5))) (inv_ne_zero hwM0)
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hvM_ne_c⟩
  obtain ⟨hv3M_ne, hv3M_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3M_ge, hv3M_ne_c⟩
  obtain ⟨hwP_ne, hwP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_ge, hwP_ne_c⟩
  -- 1. `2 * s3 ≤ b` and `s3 < s0`:
  have h2s3_le_b : 2 * s3 ≤ b := by
    have hge : ((2 * s3 : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
      rw [show uM = vM - v3M by rw [hv3M_eq]; ring]
      exact orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by dsimp only [s1, s3]; omega)).trans hvM_ge) hv3M_ge
    dsimp only [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at hge
  have hs3_lt_s0 : s3 < s0 := by omega
  -- 2. `max s1 s5 = s0`:
  have hmax15_eq_s0 : max s1 s5 = s0 := by
    rcases lt_trichotomy (max s1 s5) s0 with hlt | heq | hgt
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz0 rfl
      intro e he; fin_cases e
      · exact absurd rfl he
      · change s1 < s0; omega
      · change (M.d 2).order < s0; rw [hn2]; dsimp only [s0]; omega
      · change s3 < s0; exact hs3_lt_s0
      · change (M.d 4).order < s0; rw [hn4]; dsimp only [s0]; omega
      · change s5 < s0; omega
    · exact heq
    · exfalso
      rcases lt_trichotomy s1 s5 with h15 | h15 | h51
      · apply M.no_unique_maximal_vanishing_edge hz5 rfl
        intro e he; fin_cases e
        · change s0 < s5; omega
        · exact h15
        · change (M.d 2).order < s5; rw [hn2]; dsimp only [s5]; omega
        · change s3 < s5; omega
        · change (M.d 4).order < s5; rw [hn4]; dsimp only [s5]; omega
        · exact absurd rfl he
      · exact M.no_adj_1_5_maximal hz1 hn2 hn4 (by dsimp only [s0, s1, s5] at hgt h15; omega)
          (by dsimp only [s0, s1, s3, s5] at hgt h15 hs3_lt_s0; omega) h15.symm hvP0 hwM0
      · apply M.no_unique_maximal_vanishing_edge hz1 rfl
        intro e he; fin_cases e
        · change s0 < s1; omega
        · exact absurd rfl he
        · change (M.d 2).order < s1; rw [hn2]; dsimp only [s1]; omega
        · change s3 < s1; omega
        · change (M.d 4).order < s1; rw [hn4]; dsimp only [s1]; omega
        · exact h51
  have hs1_le_s0 : s1 ≤ s0 := le_trans (le_max_left _ _) hmax15_eq_s0.le
  have hs5_le_s0 : s5 ≤ s0 := le_trans (le_max_right _ _) hmax15_eq_s0.le
  have hr_pow3 := M.r_pow3_orderTop_and_coeff
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- 3. `3 * s0 < 2 * M.m_t` (and when `s1 = s0`, `(Dt^2 wP).order = -3 * s0`):
  have hDt_wP_of_s1 : s1 = s0 →
      (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop) ∧
      (M.Dt (M.Dt wP)).coeff (-3 * s0) ≠ 0 := fun hs1_eq => by
    have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
        ((M.r 3) ^ 3 * v3P - 2 * (M.r 5) ^ 3 * wP + EwP).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEwP)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3P_nn)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s5] at hs5_le_s0 ⊢; omega :
            1 - 3 * s0 ≤ (0 + -3 * s5) + 2 * s5)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 5).1) hwP_ge)
    have hr1_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
      have h := (hr_pow3 1).1; dsimp only [s0, s1] at hs1_eq ⊢; rwa [← hs1_eq]
    have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3 * vP).orderTop := by
      rw [show (-3 * s0 : ℤ) = -3 * s0 + 0 by omega]; exact orderTop_mul_ge hr1_ge hvP_nn
    have hdom_c : ((M.r 1) ^ 3 * vP).coeff (-3 * s0) = (κe 1) ^ 3 * B := by
      have hcm := coeff_mul_at_sum_orderTop hr1_ge hvP_nn
      have hr1_c : ((M.r 1) ^ 3).coeff (-3 * s0) = (κe 1) ^ 3 := by
        have h := (hr_pow3 1).2; dsimp only [s0, s1, κe] at hs1_eq ⊢; rwa [← hs1_eq]
      rw [add_zero, hr1_c] at hcm; exact hcm
    have hrew : M.Dt (M.Dt wP) = (M.r 1) ^ 3 * vP +
        ((M.r 3) ^ 3 * v3P - 2 * (M.r 5) ^ 3 * wP + EwP) := by
      dsimp only [wP, vP, v3P] at hNP_w ⊢; rw [hNP_w]; ring
    have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 1)) hvP0
  have hDt_vM_of_s5 : s1 < s0 → s5 = s0 →
      (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop) ∧
      (M.Dt (M.Dt vM)).coeff (-3 * s0) ≠ 0 := fun hs1_lt hs5_eq => by
    have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEvM)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ -3 * s0 + b)).trans
          (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_lt ⊢; omega :
            1 - 3 * s0 ≤ (0 + -3 * s1) + 2 * s1)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 1).1) hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
    have hr5_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
      have h := (hr_pow3 5).1; dsimp only [s0, s5] at hs5_eq ⊢; rwa [← hs5_eq]
    have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM).orderTop := by
      rw [show (-3 * s0 : ℤ) = -3 * s0 + 0 by omega]; exact orderTop_mul_ge hr5_ge hwM_nn
    have hdom_c : ((M.r 5) ^ 3 * wM).coeff (-3 * s0) = (κe 5) ^ 3 * D := by
      have hcm := coeff_mul_at_sum_orderTop hr5_ge hwM_nn
      have hr5_c : ((M.r 5) ^ 3).coeff (-3 * s0) = (κe 5) ^ 3 := by
        have h := (hr_pow3 5).2; dsimp only [s0, s5, κe] at hs5_eq ⊢; rwa [← hs5_eq]
      rw [add_zero, hr5_c] at hcm; exact hcm
    have hrew : M.Dt (M.Dt vM) = (M.r 5) ^ 3 * wM +
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM) := by
      dsimp only [uM, vM, v3M, wM] at hNM_v ⊢; rw [hNM_v]; ring
    have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 5)) hwM0
  have h3s0_lt_2mt : 3 * s0 < 2 * M.m_t := by
    by_cases hs1_eq : s1 = s0
    · obtain ⟨_, hne⟩ := hDt_wP_of_s1 hs1_eq
      by_contra hge
      exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s0 < 1 - 2 * M.m_t)).trans_le
          (hnorm.orderTop_Dt_sq_of_holo hwP_nn)))
    · have hs1_lt : s1 < s0 := lt_of_le_of_ne hs1_le_s0 hs1_eq
      have hs5_eq : s5 = s0 := by omega
      obtain ⟨_, hne⟩ := hDt_vM_of_s5 hs1_lt hs5_eq
      by_contra hge
      exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s0 < 1 - 2 * M.m_t)).trans_le
          (hnorm.orderTop_Dt_sq_of_holo hvM_nn)))
  -- 4. `Dt^2 uM` has unique dominant term `-2 * r_0^3 * uM` at `-3 * s0 + b`, forcing `b = M.m_t`:
  have hb_eq_mt : b = M.m_t := by
    have hrem : ((-3 * s0 + b + 1 : ℤ) : WithTop ℤ) ≤
        (-(M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * v3M + EuM).orderTop := by
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : -3 * s0 + b + 1 ≤ 0)).trans hEuM)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_le_s0 hab_2s0 ⊢; omega :
            -3 * s0 + b + 1 ≤ -3 * s1 + 2 * s1)).trans
          (orderTop_mul_ge (hr_pow3 1).1 hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 hab_2s0 ⊢; omega :
            -3 * s0 + b + 1 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
    have hdom_ge : ((-3 * s0 + b : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uM).orderTop := by
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : -3 * s0 + b ≤ (0 + -3 * s0) + b)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huM_ge)
    have hrew : M.Dt (M.Dt uM) = -2 * (M.r 0) ^ 3 * uM +
        (-(M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * v3M + EuM) := by
      dsimp only [uM, vM, v3M] at hNM_u ⊢; rw [hNM_u]; ring
    have hrhs_ge : ((-3 * s0 + b : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    by_contra hne
    obtain ⟨_, _, _, hlhs_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne
      (by dsimp only [b] at hb_pos; omega) hne
    exact hlhs_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [b] at h3s0_lt_2mt ⊢; omega :
          uM.order - 2 * M.m_t < -3 * s0 + b)).trans_le hrhs_ge))
  -- 5. Split on `s1 = s0` vs `s1 < s0`:
  rcases lt_or_eq_of_le hs1_le_s0 with hs1_lt | hs1_eq
  · -- Subcase I.B (`s1 < s0`, so `s5 = s0`):
    have hs5_eq : s5 = s0 := by omega
    obtain ⟨hvM_Dt_ge, hvM_Dt_ne⟩ := hDt_vM_of_s5 hs1_lt hs5_eq
    obtain ⟨_, _, hvM_ch, hvM_min⟩ :=
      hnorm.orderTop_of_Dt_sq_order hvM_nn _hvM0 hvM_Dt_ge hvM_Dt_ne
    have hlt_mt : -3 * s0 + 2 * M.m_t < M.m_t := by omega
    rw [min_eq_right hlt_mt.le] at hvM_min
    have h2s1_eq : 2 * s1 = 2 * M.m_t - 3 * s0 := by
      have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_min, hvM_ch⟩).2
      rw [hvM_ord] at ho; dsimp only [s1]; omega
    -- Symmetrically `Dt^2 v3M` has unique dominant term `r_5^3 * wM` at `-3 * s0`:
    have hv3M_Dt : (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt v3M)).orderTop) ∧
        (M.Dt (M.Dt v3M)).coeff (-3 * s0) ≠ 0 := by
      have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
          ((M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM - 2 * (M.r 3) ^ 3 * v3M + Ev3M).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_)
          ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEv3M)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ -3 * s0 + b)).trans
            (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_lt ⊢; omega :
              1 - 3 * s0 ≤ -3 * s1 + 2 * s1)).trans
            (orderTop_mul_ge (hr_pow3 1).1 hvM_ge)
        · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 ⊢; omega :
              1 - 3 * s0 ≤ (0 + -3 * s3) + 2 * s3)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 3).1) hv3M_ge)
      have hr5_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
        have h := (hr_pow3 5).1; dsimp only [s0, s5] at hs5_eq ⊢; rwa [← hs5_eq]
      have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM).orderTop := by
        rw [show (-3 * s0 : ℤ) = -3 * s0 + 0 by omega]; exact orderTop_mul_ge hr5_ge hwM_nn
      have hdom_c : ((M.r 5) ^ 3 * wM).coeff (-3 * s0) = (κe 5) ^ 3 * D := by
        have hcm := coeff_mul_at_sum_orderTop hr5_ge hwM_nn
        have hr5_c : ((M.r 5) ^ 3).coeff (-3 * s0) = (κe 5) ^ 3 := by
          have h := (hr_pow3 5).2; dsimp only [s0, s5, κe] at hs5_eq ⊢; rwa [← hs5_eq]
        rw [add_zero, hr5_c] at hcm; exact hcm
      have hrew : M.Dt (M.Dt v3M) = (M.r 5) ^ 3 * wM +
          ((M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM - 2 * (M.r 3) ^ 3 * v3M + Ev3M) := by
        dsimp only [uM, vM, v3M, wM] at hNM_v3 ⊢; rw [hNM_v3]; ring
      have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt v3M)).orderTop := by
        rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
      refine ⟨hge, ?_⟩
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
      exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 5)) hwM0
    obtain ⟨_, _, hv3M_ch, hv3M_min⟩ :=
      hnorm.orderTop_of_Dt_sq_order hv3M_nn hv3M_c0 hv3M_Dt.1 hv3M_Dt.2
    rw [min_eq_right hlt_mt.le] at hv3M_min
    have h2s3_eq : 2 * s3 = 2 * M.m_t - 3 * s0 := by
      have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hv3M_min, hv3M_ch⟩).2
      rw [hv3M_ord] at ho; dsimp only [s3]; omega
    -- Now `-2 * r_0^3 * uP` uniquely dominates `Dt^2 uP` at `-3 * s0 + a < a - 2 * M.m_t`!
    have hrem_uP : ((-3 * s0 + a + 1 : ℤ) : WithTop ℤ) ≤
        (-(M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P + EuP).orderTop := by
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s0 + a + 1 ≤ 0)).trans hEuP)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at h2s1_eq hab_2s0 ⊢; omega :
            -3 * s0 + a + 1 ≤ -3 * s1 + 0)).trans
          (orderTop_mul_ge (hr_pow3 1).1 hvP_nn)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at h2s3_eq hab_2s0 ⊢; omega :
            -3 * s0 + a + 1 ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3P_nn)
    have hdom_uP_ge : ((-3 * s0 + a : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uP).orderTop := by
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : -3 * s0 + a ≤ (0 + -3 * s0) + a)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_ge)
    have hrew_uP : M.Dt (M.Dt uP) = -2 * (M.r 0) ^ 3 * uP +
        (-(M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P + EuP) := by
      dsimp only [uP, vP, v3P] at hNP_u ⊢; rw [hNP_u]; ring
    have hrhs_uP_ge : ((-3 * s0 + a : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
      rw [hrew_uP]; exact orderTop_add_ge hdom_uP_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem_uP)
    have ha_ne_mt : uP.order ≠ M.m_t := by
      dsimp only [s0, a, b] at hz0 hab_2s0 hb_eq_mt h3s0_lt_2mt
      omega
    obtain ⟨_, _, _, hlhs_uP_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huP_ne
      (by dsimp only [a] at ha_pos; omega) ha_ne_mt
    exact hlhs_uP_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [a] at h3s0_lt_2mt ⊢; omega :
          uP.order - 2 * M.m_t < -3 * s0 + a)).trans_le hrhs_uP_ge))
  · -- Subcase I.A (`s1 = s0`):
    have hr1_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
      have h := (hr_pow3 1).1; dsimp only [s0, s1] at hs1_eq ⊢; rwa [← hs1_eq]
    have hr1_c : ((M.r 1) ^ 3).coeff (-3 * s0) = (κe 1) ^ 3 := by
      have h := (hr_pow3 1).2; dsimp only [s0, s1, κe] at hs1_eq ⊢; rwa [← hs1_eq]
    -- `Dt^2 uP` is dominated by `-r_1^3 * vP` at `-3 * s0`, fixing `a = 2 * M.m_t - 3 * s0` (`5 * s0 = 3 * M.m_t`):
    have hDt_uP : (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop) ∧
        (M.Dt (M.Dt uP)).coeff (-3 * s0) = -(κe 1) ^ 3 * B := by
      have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
          (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * v3P + EuP).orderTop := by
        refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
          ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEuP)
        · rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega :
              1 - 3 * s0 ≤ (0 + -3 * s0) + a)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_ge)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 ⊢; omega :
              1 - 3 * s0 ≤ -3 * s3 + 0)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hv3P_nn)
      have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * vP).orderTop := by
        rw [orderTop_neg_mul_eq, show (-3 * s0 : ℤ) = -3 * s0 + 0 by omega]
        exact orderTop_mul_ge hr1_ge hvP_nn
      have hdom_c : (-(M.r 1) ^ 3 * vP).coeff (-3 * s0) = -(κe 1) ^ 3 * B := by
        rw [coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop hr1_ge hvP_nn
        rw [add_zero, hr1_c] at hcm; rw [hcm]; dsimp only [B]; ring
      have hrew : M.Dt (M.Dt uP) = -(M.r 1) ^ 3 * vP +
          (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * v3P + EuP) := by
        dsimp only [uP, vP, v3P] at hNP_u ⊢; rw [hNP_u]; ring
      have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
        rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
      refine ⟨hge, ?_⟩
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    have ha_lt_mt : a < M.m_t := by omega
    obtain ⟨_, huP_Dt_ord, huP_Dt_c, _⟩ := hnorm.order_Dt_sq_of_ne_m_t huP_ne (by omega) (by omega)
    have hDt_uP_ne : (M.Dt (M.Dt uP)).coeff (-3 * s0) ≠ 0 := by
      rw [hDt_uP.2]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 1))) hvP0
    have ha_eq : a = 2 * M.m_t - 3 * s0 := by
      have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hDt_uP.1, hDt_uP_ne⟩).2
      rw [huP_Dt_ord] at ho; dsimp only [a] at ho ⊢; omega
    have h5s0_eq : 5 * s0 = 3 * M.m_t := by omega
    -- Also `2 * s5 = a = 2 * M.m_t - 3 * s0` from `hDt_wP_of_s1 hs1_eq`:
    obtain ⟨hwP_Dt_ge, hwP_Dt_ne⟩ := hDt_wP_of_s1 hs1_eq
    obtain ⟨_, _, hwP_ch, hwP_min⟩ :=
      hnorm.orderTop_of_Dt_sq_order hwP_nn hwP0 hwP_Dt_ge hwP_Dt_ne
    rw [min_eq_right (by omega : -3 * s0 + 2 * M.m_t ≤ M.m_t)] at hwP_min
    have h2s5_eq : 2 * s5 = 2 * M.m_t - 3 * s0 := by
      have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_min, hwP_ch⟩).2
      rw [hwP_ord] at ho; dsimp only [s5]; omega
    -- Note `6 * s5 = s0`, so `-3 * s5 > 2 * s0 - 2 * M.m_t` AND `s5 < s0`!
    have hs5_lt_s0 : s5 < s0 := by omega
    have h3s5_gt : 2 * s0 - 2 * M.m_t < -3 * s5 := by omega
    -- Potential at `-s0`: `κe 1 = -κe 0`:
    have hκ1_eq : κe 1 = -κe 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s0)) M.hr_sum
      have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s0) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by dsimp only [s0]; omega)]
      have ho : ∀ (e : Fin 6), (M.d e).order < s0 → (M.r e).coeff (-s0) = 0 := fun e hlt => by
        have hge : ((1 - s0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
              (M.order_r_and_coeff e).1, WithTop.coe_le_coe]; omega
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -s0 < 1 - s0)).trans_le hge)
      rw [Fin.sum_univ_six] at hc
      simp only [HahnSeries.coeff_add,
        ho 2 (by rw [hn2]; dsimp only [s0]; omega),
        ho 3 hs3_lt_s0,
        ho 4 (by rw [hn4]; dsimp only [s0]; omega),
        ho 5 hs5_lt_s0, add_zero, hrhs] at hc
      have h1c : (M.r 1).coeff (-s0) = κe 1 := by dsimp only [κe, s0, s1] at hs1_eq ⊢; rw [hs1_eq]
      rw [h1c] at hc
      change κe 0 + κe 1 = 0 at hc
      linear_combination hc
    -- Now `-r_0^3 * uM` uniquely dominates `Dt^2 vM` at `-3 * s0 + b = 2 * s0 - 2 * M.m_t`:
    have hidx_vM : -3 * s0 + b = 2 * s0 - 2 * M.m_t := by omega
    have hvM_rhs_c : (M.Dt (M.Dt vM)).coeff (2 * s0 - 2 * M.m_t) = -(κe 0) ^ 3 * uM.coeff b := by
      have hrem : ((2 * s0 - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤
          (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + (M.r 5) ^ 3 * wM + EvM).orderTop := by
        refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_)
          ((WithTop.coe_le_coe.mpr (by omega : 2 * s0 - 2 * M.m_t + 1 ≤ 0)).trans hEvM)
        · rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_eq h5s0_eq ⊢; omega :
              2 * s0 - 2 * M.m_t + 1 ≤ (0 + -3 * s0) + 2 * s1)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvM_ge)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s3] at hs3_lt_s0 h5s0_eq ⊢; omega :
              2 * s0 - 2 * M.m_t + 1 ≤ -3 * s3 + 2 * s3)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s5] at h3s5_gt ⊢; omega :
              2 * s0 - 2 * M.m_t + 1 ≤ -3 * s5 + 0)).trans
            (orderTop_mul_ge (hr_pow3 5).1 hwM_nn)
      have hdom_c : (-(M.r 0) ^ 3 * uM).coeff (2 * s0 - 2 * M.m_t) = -(κe 0) ^ 3 * uM.coeff b := by
        rw [← hidx_vM, coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huM_ge
        rw [(hr_pow3 0).2] at hcm; rw [hcm]; dsimp only [κe, s0]; ring
      have hrew : M.Dt (M.Dt vM) = -(M.r 0) ^ 3 * uM +
          (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + (M.r 5) ^ 3 * wM + EvM) := by
        dsimp only [uM, vM, v3M, wM] at hNM_v ⊢; rw [hNM_v]; ring
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    let A_u : κ := uP.coeff a; let C_u : κ := uM.coeff b; let E_v : κ := vM.coeff (2 * s0)
    have huP_bal :
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ))) * A_u =
          (κe 0) ^ 3 * B := by
      have hc := (hnorm.orderTop_Dt_sq_and_coeff huP_ge).2
      rw [show a - 2 * M.m_t = -3 * s0 by omega, hDt_uP.2, hκ1_eq] at hc
      dsimp only [A_u]; linear_combination -hc
    have hvM_ge0 : ((2 * s0 : ℤ) : WithTop ℤ) ≤ vM.orderTop := by
      dsimp only [s0, s1] at hs1_eq hvM_ge ⊢; rwa [← hs1_eq]
    have hvM_bal := (hnorm.orderTop_Dt_sq_and_coeff hvM_ge0).2
    change (M.Dt (M.Dt vM)).coeff (2 * s0 - 2 * M.m_t) =
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * s0 : ℤ) : κ) * (((2 * s0 - M.m_t : ℤ) : κ))) * E_v at hvM_bal
    rw [hvM_rhs_c] at hvM_bal
    have hprod_0 : A_u * C_u * (κe 0) ^ 2 = 1 := by
      have hcm := coeff_mul_at_sum_orderTop huP_ge huM_ge
      rw [hu_prod, hab_2s0, (M.order_ZL_and_coeff 0).2] at hcm
      change ((κe 0)⁻¹) ^ 2 = A_u * C_u at hcm
      rw [← hcm, ← mul_pow, inv_mul_cancel₀ (hκe_ne 0), one_pow]
    have hprod_1 : B * E_v * (κe 0) ^ 2 = 1 := by
      have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge0
      change (vP * vM).coeff (0 + 2 * s0) = B * E_v at hcm
      have hZ1 := (M.order_ZL_and_coeff 1).2
      dsimp only [s0, s1] at hs1_eq hcm
      rw [hs1_eq] at hZ1
      rw [hv_prod, zero_add, hZ1] at hcm
      dsimp only [κe, s1] at hκ1_eq
      rw [hs1_eq] at hκ1_eq
      change (((M.r 1).coeff (-(M.d 0).order))⁻¹) ^ 2 = B * E_v at hcm
      rw [hκ1_eq, ← neg_one_mul (κe 0), mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul] at hcm
      have hcm' : ((κe 0)⁻¹) ^ 2 = B * E_v := by rw [← hcm]; ring
      rw [← hcm', ← mul_pow, inv_mul_cancel₀ (hκe_ne 0), one_pow]
    have hmt_ne : ((M.m_t : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega)
    have hquad_κ :
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2) *
          (((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ)) +
            (((2 * s0 : ℤ) : κ) * (((2 * s0 - M.m_t : ℤ) : κ)))) = 0 := by
      change -(κe 0) ^ 3 * C_u = _ at hvM_bal
      linear_combination
        (C_u * (κe 0) ^ 2) * huP_bal - (B * (κe 0) ^ 2) * hvM_bal -
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ))) * hprod_0 -
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * s0 : ℤ) : κ) * (((2 * s0 - M.m_t : ℤ) : κ))) * hprod_1
    have hquad_Z_κ :
        (((a * (a - M.m_t) + 2 * s0 * (2 * s0 - M.m_t) : ℤ) : κ)) = 0 := by
      have h0 := (mul_eq_zero.mp hquad_κ).resolve_left (pow_ne_zero 2 (inv_ne_zero hmt_ne))
      push_cast at h0 ⊢; exact h0
    have hquad_Z : a * (a - M.m_t) + 2 * s0 * (2 * s0 - M.m_t) = 0 :=
      Int.cast_eq_zero.mp hquad_Z_κ
    -- With `5 * s0 = 3 * M.m_t` and `a = 2 * M.m_t - 3 * s0`, `9 * LHS = 2 * s0^2 > 0`!
    have h9 : 9 * (a * (a - M.m_t) + 2 * s0 * (2 * s0 - M.m_t)) = 2 * s0 ^ 2 := by
      have h3mt : 3 * M.m_t = 5 * s0 := h5s0_eq.symm
      have h3a : 3 * a = s0 := by omega
      calc 9 * (a * (a - M.m_t) + 2 * s0 * (2 * s0 - M.m_t))
          = (3 * a) * (3 * a - 3 * M.m_t) + 6 * s0 * (6 * s0 - 3 * M.m_t) := by ring
        _ = s0 * (s0 - 5 * s0) + 6 * s0 * (6 * s0 - 5 * s0) := by rw [h3a, h3mt]
        _ = 2 * s0 ^ 2 := by ring
    rw [hquad_Z, mul_zero] at h9
    have hs0_pos : 0 < 2 * s0 ^ 2 := by
      have : 0 < s0 := by dsimp only [s0]; omega
      positivity
    omega

/-- Excludes an attached triangle `{0, 1, 3, 5}` (`2, 4` order `0`) with a true pair on `0 = (0, 1)`,
without assuming `s 3 ≤ s 1` (by `Equiv.swap 0 1` symmetry, `0 sorry`). -/
private lemma no_attached_triangle_true_pair (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (hwP0 : (M.qP 3 - M.qP 2).coeff 0 = 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0) : False := by
  by_cases hs31 : (M.d 3).order ≤ (M.d 1).order
  · exact M.no_attached_triangle_true_pair_ord hnorm hz0 hz1 hn2 hz3 hn4 hz5 hs31
      huP0 huM0 hvP0 hvM0 hwP0 hwM0
  · exact (M.perm (Equiv.swap 0 1)).no_attached_triangle_true_pair_ord hnorm
      (by change 1 ≤ (M.d 0).order; exact hz0)
      (by change 1 ≤ (M.d 3).order; exact hz3)
      (by change (M.d 4).order = 0; exact hn4)
      (by change 1 ≤ (M.d 1).order; exact hz1)
      (by change (M.d 2).order = 0; exact hn2)
      (by change 1 ≤ (M.d 5).order; exact hz5)
      (by change (M.d 1).order ≤ (M.d 3).order; omega)
      (by change (M.qP 0 - M.qP 1).coeff 0 = 0
          rw [show M.qP 0 - M.qP 1 = -(M.qP 1 - M.qP 0) by ring, HahnSeries.coeff_neg, huP0, neg_zero])
      (by change (M.qM 0 - M.qM 1).coeff 0 = 0
          rw [show M.qM 0 - M.qM 1 = -(M.qM 1 - M.qM 0) by ring, HahnSeries.coeff_neg, huM0, neg_zero])
      (by change (M.qP 2 - M.qP 1).coeff 0 ≠ 0
          rw [show M.qP 2 - M.qP 1 = (M.qP 2 - M.qP 0) - (M.qP 1 - M.qP 0) by ring,
              HahnSeries.coeff_sub, huP0, sub_zero]; exact hvP0)
      (by change (M.qM 2 - M.qM 1).coeff 0 = 0
          rw [show M.qM 2 - M.qM 1 = (M.qM 2 - M.qM 0) - (M.qM 1 - M.qM 0) by ring,
              HahnSeries.coeff_sub, hvM0, huM0, sub_zero])
      (by change (M.qP 3 - M.qP 2).coeff 0 = 0; exact hwP0)
      (by change (M.qM 3 - M.qM 2).coeff 0 ≠ 0; exact hwM0)

end FourZerosPartI

/-! ## 3. Shared Nontrue-Edge Relative Series & Part II.U: Unequal Triangle Orders (`saari_equal_mass.tex:3780–3812`, `0 sorry`) -/

section FourZerosPartIIU

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Universal relative squared-distance & reciprocal series `(δe, ρe)` for a nontrue vanishing edge
`(M.d e).order = se` (`M.ZL e = single (2 * se) 1 * (e0 * t1)` with `e0(0), t1(0) ≠ 0`, `0 sorry`). -/
private lemma nontrue_edge_rel_series (M : FiniteInertialLaurentModel κ)
    (e : Fin 6) (se : ℤ) (e0 t1 : LaurentSeries κ)
    (hse : (M.d e).order = se)
    (he0_nn : ((0 : ℤ) : WithTop ℤ) ≤ e0.orderTop)
    (ht1_nn : ((0 : ℤ) : WithTop ℤ) ≤ t1.orderTop)
    (he0_ne : e0.coeff 0 ≠ 0)
    (hZ_eq : M.ZL e = HahnSeries.single (2 * se) 1 * (e0 * t1)) :
    let κe : κ := (M.r e).coeff (-se)
    let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * (e0 * t1) - 1
    let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e - 1
    κe ≠ 0 ∧
    t1.coeff 0 ≠ 0 ∧
    e0.coeff 0 * t1.coeff 0 = (κe⁻¹) ^ 2 ∧
    (((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop) ∧
    (((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop) ∧
    (1 + δe) * (1 + ρe) ^ 2 = 1 ∧
    δe = HahnSeries.C ((t1.coeff 0)⁻¹) * (t1 - HahnSeries.C (t1.coeff 0)) +
         HahnSeries.C ((e0.coeff 0)⁻¹) * (e0 - HahnSeries.C (e0.coeff 0)) +
         HahnSeries.C (κe ^ 2) * (e0 - HahnSeries.C (e0.coeff 0)) *
           (t1 - HahnSeries.C (t1.coeff 0)) ∧
    M.r e = HahnSeries.C κe * (HahnSeries.single (-se) 1 * (1 + ρe)) ∧
    (∀ j : ℤ, j ≠ 0 → (M.r e).coeff (-se + j) = κe * ρe.coeff j) := by
  intro κe δe ρe
  have hκe_ne : κe ≠ 0 := by
    dsimp only [κe]; rw [← hse, ← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have hprod0 : e0.coeff 0 * t1.coeff 0 = (κe⁻¹) ^ 2 := by
    have hc := (M.order_ZL_and_coeff e).2
    rw [hse] at hc
    change (M.ZL e).coeff (2 * se) = (κe⁻¹) ^ 2 at hc
    rw [hZ_eq, HahnSeries.coeff_single_mul, sub_self, one_mul] at hc
    have hcm := coeff_mul_at_sum_orderTop he0_nn ht1_nn
    rw [add_zero] at hcm
    exact hcm.symm.trans hc
  have ht1_ne : t1.coeff 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hprod0
    exact pow_ne_zero 2 (inv_ne_zero hκe_ne) hprod0.symm
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
  have hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + (0 + 0))).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge he0_nn ht1_nn))) h1_nn) ?_
    have hcm := coeff_mul_at_sum_orderTop he0_nn ht1_nn
    rw [add_zero, hprod0] at hcm
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hcm, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
        ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_same, sub_self]
  have hre_ge : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
        (M.order_r_and_coeff e).1, hse]
  have hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
    have h0 : ((0 : ℤ) : WithTop ℤ) ≤
        (HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e).orderTop := by
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + se) + -se)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
      rw [HahnSeries.orderTop_single one_ne_zero]
    refine succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge h0 h1_nn) ?_
    rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_single_mul, zero_sub, one_mul]
    change κe⁻¹ * κe - (1 : LaurentSeries κ).coeff 0 = 0
    rw [inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
        HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  have hrel : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
    dsimp only [δe, ρe]
    have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
    have h2 : (HahnSeries.single (-2 * se) (1 : κ)) * (HahnSeries.single se 1) ^ 2 = 1 := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
          show (-2 * se + (se + se) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
    have h3 : (HahnSeries.single (-2 * se) (1 : κ)) * M.ZL e = e0 * t1 := by
      rw [hZ_eq, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
          show (-2 * se + 2 * se : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
    have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
    calc (1 + (HahnSeries.C (κe ^ 2) * (e0 * t1) - 1)) *
            (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e - 1)) ^ 2
        = HahnSeries.C (κe ^ 2) * ((HahnSeries.single (-2 * se) 1) * M.ZL e) *
            (HahnSeries.C κe⁻¹ ^ 2 * HahnSeries.single se 1 ^ 2 * (M.r e) ^ 2) := by
          rw [h3]; ring
      _ = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
            (HahnSeries.single (-2 * se) 1 * HahnSeries.single se 1 ^ 2) *
            (M.ZL e * (M.r e) ^ 2) := by ring
      _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
  have hδ_decomp : δe =
      HahnSeries.C ((t1.coeff 0)⁻¹) * (t1 - HahnSeries.C (t1.coeff 0)) +
      HahnSeries.C ((e0.coeff 0)⁻¹) * (e0 - HahnSeries.C (e0.coeff 0)) +
      HahnSeries.C (κe ^ 2) * (e0 - HahnSeries.C (e0.coeff 0)) *
        (t1 - HahnSeries.C (t1.coeff 0)) := by
    dsimp only [δe]
    have hxy1 : κe ^ 2 * (e0.coeff 0 * t1.coeff 0) = 1 := by
      rw [hprod0, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow]
    have hx_eq : κe ^ 2 * e0.coeff 0 = (t1.coeff 0)⁻¹ := by
      apply mul_right_cancel₀ ht1_ne
      rw [inv_mul_cancel₀ ht1_ne]; linear_combination hxy1
    have hy_eq : κe ^ 2 * t1.coeff 0 = (e0.coeff 0)⁻¹ := by
      apply mul_right_cancel₀ he0_ne
      rw [inv_mul_cancel₀ he0_ne]; linear_combination hxy1
    have hC1 : HahnSeries.C (κe ^ 2) * (HahnSeries.C (e0.coeff 0) * HahnSeries.C (t1.coeff 0)) =
        (1 : LaurentSeries κ) := by
      rw [← map_mul, ← map_mul, hxy1, map_one]
    have hCx : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (e0.coeff 0) =
        HahnSeries.C ((t1.coeff 0)⁻¹) := by rw [← map_mul, hx_eq]
    have hCy : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (t1.coeff 0) =
        HahnSeries.C ((e0.coeff 0)⁻¹) := by rw [← map_mul, hy_eq]
    have hIt : (HahnSeries.C ((t1.coeff 0)⁻¹) : LaurentSeries κ) * HahnSeries.C (t1.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ht1_ne, map_one]
    have hIe : (HahnSeries.C ((e0.coeff 0)⁻¹) : LaurentSeries κ) * HahnSeries.C (e0.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ he0_ne, map_one]
    linear_combination t1 * hCx + e0 * hCy + hIt + hIe - hC1
  have hr_rew : M.r e = HahnSeries.C κe * (HahnSeries.single (-se) 1 * (1 + ρe)) := by
    dsimp only [ρe]; rw [add_sub_cancel]
    have hC1 : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C κe⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
    have hS1 : (HahnSeries.single (-se) (1 : κ)) * HahnSeries.single se 1 = 1 := by
      rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
    calc M.r e = (HahnSeries.C κe * HahnSeries.C κe⁻¹) *
            (HahnSeries.single (-se) 1 * HahnSeries.single se 1) * M.r e := by
          rw [hC1, hS1, one_mul, one_mul]
      _ = HahnSeries.C κe * (HahnSeries.single (-se) 1 *
            (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e)) := by ring
  refine ⟨hκe_ne, ht1_ne, hprod0, hδ1, hρ1, hrel, hδ_decomp, hr_rew, fun j hj => ?_⟩
  rw [hr_rew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
      HahnSeries.coeff_single_mul, show (-se + j - -se : ℤ) = j by omega, one_mul,
      HahnSeries.coeff_add,
      show (1 : LaurentSeries κ).coeff j = 0 by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne hj],
      zero_add]

set_option maxHeartbeats 1000000 in
/-- Excludes an attached triangle `{0, 1, 3, 5}` (`2, 4` order `0`) with distinct limiting positions
(`A ≠ 0, B ≠ 0, B - A ≠ 0, D ≠ 0`) and unequal triangle orders (`¬(s0 = s1 ∧ s1 = s3)`,
`saari_equal_mass.tex:3780–3812`, `0 sorry`). -/
private lemma no_attached_triangle_distinct_unequal (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hv3P0 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0)
    (_huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (_hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (hwP0 : (M.qP 3 - M.qP 2).coeff 0 = 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0)
    (hunequal : ¬((M.d 0).order = (M.d 1).order ∧ (M.d 1).order = (M.d 3).order)) : False := by
  obtain ⟨EuP, _, _, EwP, _, EuM, EvM, Ev3M, EwM, _,
    hEuP, _, _, hEwP, _, hEuM, hEvM, hEv3M, hEwM, _,
    ⟨hNP_u, _, _, hNP_w, _⟩, ⟨hNM_u, hNM_v, hNM_v3, hNM_w, _⟩⟩ := M.att_newton_split_pm hn2 hn4
  let s0 := (M.d 0).order; let s1 := (M.d 1).order
  let s3 := (M.d 3).order; let s5 := (M.d 5).order
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let v3P := M.qP 2 - M.qP 1; let v3M := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  have hv3P_eq : v3P = vP - uP := by dsimp only [v3P, vP, uP]; ring
  have hv3M_eq : v3M = vM - uM := by dsimp only [v3M, vM, uM]; ring
  let A : κ := uP.coeff 0; let B : κ := vP.coeff 0; let D : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hv3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, huP0⟩
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hv3P_ne, hv3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3P_nn, hv3P0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hv3_prod : v3P * v3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hw_prod : wP * wM = M.ZL 5 := (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨huM_ge, huM_c⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 (hZ_ge 0) hu_prod
  obtain ⟨hvM_ge, hvM_c⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hv3M_ge, hv3M_c⟩ := orderTop_and_coeff_of_mul_eq hv3P_ne hv3P_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, hwP_c⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 5)
    (by rw [mul_comm]; exact hw_prod)
  rw [sub_zero] at huM_ge huM_c hvM_ge hvM_c hv3M_ge hv3M_c hwP_ge hwP_c
  let κe : Fin 6 → κ := fun e => (M.r e).coeff (-(M.d e).order)
  have hκe_ne : ∀ e : Fin 6, κe e ≠ 0 := fun e => by
    dsimp only [κe]; rw [← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have huM_ne_c : uM.coeff (2 * s0) ≠ 0 := by
    dsimp only [s0]; rw [huM_c, (M.order_ZL_and_coeff 0).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 0))) (inv_ne_zero huP0)
  have hvM_ne_c : vM.coeff (2 * s1) ≠ 0 := by
    dsimp only [s1]; rw [hvM_c, (M.order_ZL_and_coeff 1).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 1))) (inv_ne_zero hvP0)
  have hv3M_ne_c : v3M.coeff (2 * s3) ≠ 0 := by
    dsimp only [s3]; rw [hv3M_c, (M.order_ZL_and_coeff 3).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 3))) (inv_ne_zero hv3P0)
  have hwP_ne_c : wP.coeff (2 * s5) ≠ 0 := by
    dsimp only [s5]; rw [hwP_c, (M.order_ZL_and_coeff 5).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 5))) (inv_ne_zero hwM0)
  obtain ⟨huM_ne, huM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huM_ge, huM_ne_c⟩
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hvM_ne_c⟩
  obtain ⟨hv3M_ne, hv3M_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3M_ge, hv3M_ne_c⟩
  obtain ⟨hwP_ne, hwP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_ge, hwP_ne_c⟩
  -- 1. Ultrametric minimum on `{s0, s1, s3}` + `no_unique_maximal` + `no_adj_1_5_maximal`
  -- force `s1 = s3 < s0 = s5`!
  have hs3_min : min s0 s1 ≤ s3 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (show 2 * min s0 s1 ≤ 2 * (M.d 1).order by
        dsimp only [s0, s1]; omega)).trans hvM_ge)
      ((WithTop.coe_le_coe.mpr (show 2 * min s0 s1 ≤ 2 * (M.d 0).order by
        dsimp only [s0, s1]; omega)).trans huM_ge)
    rw [← hv3M_eq, ← HahnSeries.order_eq_orderTop_of_ne_zero hv3M_ne, hv3M_ord, WithTop.coe_le_coe] at h
    dsimp only [s3]; omega
  have hs1_min : min s0 s3 ≤ s1 := by
    have h := orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (show 2 * min s0 s3 ≤ 2 * (M.d 0).order by
        dsimp only [s0, s3]; omega)).trans huM_ge)
      ((WithTop.coe_le_coe.mpr (show 2 * min s0 s3 ≤ 2 * (M.d 3).order by
        dsimp only [s0, s3]; omega)).trans hv3M_ge)
    rw [show uM + v3M = vM by rw [hv3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne, hvM_ord, WithTop.coe_le_coe] at h
    dsimp only [s1]; omega
  have hs0_min : min s1 s3 ≤ s0 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (show 2 * min s1 s3 ≤ 2 * (M.d 1).order by
        dsimp only [s1, s3]; omega)).trans hvM_ge)
      ((WithTop.coe_le_coe.mpr (show 2 * min s1 s3 ≤ 2 * (M.d 3).order by
        dsimp only [s1, s3]; omega)).trans hv3M_ge)
    rw [show vM - v3M = uM by rw [hv3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, huM_ord, WithTop.coe_le_coe] at h
    dsimp only [s0]; omega
  -- Rule out `s0 < s1` (`s3 = s0 < s1`) and `s0 = s1 < s3` (`s3` largest):
  have hs13_lt_s0 : s1 = s3 ∧ s1 < s0 ∧ s5 = s0 := by
    rcases lt_trichotomy s0 s1 with h01 | h01 | h10
    · exfalso
      have hs30 : s3 = s0 := by omega
      have hs51 : s5 = s1 := by
        rcases lt_trichotomy s5 s1 with hlt | heq | hgt
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz1 rfl
          intro e he; fin_cases e
          · exact h01
          · exact absurd rfl he
          · change (M.d 2).order < s1; rw [hn2]; dsimp only [s1]; omega
          · change s3 < s1; omega
          · change (M.d 4).order < s1; rw [hn4]; dsimp only [s1]; omega
          · exact hlt
        · exact heq
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz5 rfl
          intro e he; fin_cases e
          · change s0 < s5; omega
          · exact hgt
          · change (M.d 2).order < s5; rw [hn2]; dsimp only [s5]; omega
          · change s3 < s5; omega
          · change (M.d 4).order < s5; rw [hn4]; dsimp only [s5]; omega
          · exact absurd rfl he
      exact M.no_adj_1_5_maximal hz1 hn2 hn4 h01 (by omega) hs51 hvP0 hwM0
    · exfalso
      have hs1_lt_s3 : s1 < s3 := by
        dsimp only [s0, s1, s3] at hunequal h01 hs3_min hs1_min hs0_min ⊢; omega
      have hs53 : s5 = s3 := by
        rcases lt_trichotomy s5 s3 with hlt | heq | hgt
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz3 rfl
          intro e he; fin_cases e
          · change s0 < s3; omega
          · exact hs1_lt_s3
          · change (M.d 2).order < s3; rw [hn2]; dsimp only [s3]; omega
          · exact absurd rfl he
          · change (M.d 4).order < s3; rw [hn4]; dsimp only [s3]; omega
          · exact hlt
        · exact heq
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz5 rfl
          intro e he; fin_cases e
          · change s0 < s5; omega
          · change s1 < s5; omega
          · change (M.d 2).order < s5; rw [hn2]; dsimp only [s5]; omega
          · exact hgt
          · change (M.d 4).order < s5; rw [hn4]; dsimp only [s5]; omega
          · exact absurd rfl he
      exact (M.perm (Equiv.swap 0 1)).no_adj_1_5_maximal
        (by change 1 ≤ (M.d 3).order; exact hz3)
        (by change (M.d 4).order = 0; exact hn4)
        (by change (M.d 2).order = 0; exact hn2)
        (by change s0 < s3; omega)
        (by change s1 < s3; exact hs1_lt_s3)
        (by change s5 = s3; exact hs53)
        (by change (M.qP 2 - M.qP 1).coeff 0 ≠ 0; exact hv3P0)
        (by change (M.qM 3 - M.qM 2).coeff 0 ≠ 0; exact hwM0)
    · have hs13 : s1 = s3 := by omega
      have hs50 : s5 = s0 := by
        rcases lt_trichotomy s5 s0 with hlt | heq | hgt
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz0 rfl
          intro e he; fin_cases e
          · exact absurd rfl he
          · exact h10
          · change (M.d 2).order < s0; rw [hn2]; dsimp only [s0]; omega
          · change s3 < s0; omega
          · change (M.d 4).order < s0; rw [hn4]; dsimp only [s0]; omega
          · exact hlt
        · exact heq
        · exfalso; apply M.no_unique_maximal_vanishing_edge hz5 rfl
          intro e he; fin_cases e
          · exact hgt
          · change s1 < s5; omega
          · change (M.d 2).order < s5; rw [hn2]; dsimp only [s5]; omega
          · change s3 < s5; omega
          · change (M.d 4).order < s5; rw [hn4]; dsimp only [s5]; omega
          · exact absurd rfl he
      exact ⟨hs13, h10, hs50⟩
  obtain ⟨hs13, hs1_lt_s0, hs50⟩ := hs13_lt_s0
  let k := s1
  have hk_pos : 1 ≤ k := hz1
  have hr_pow3 := M.r_pow3_orderTop_and_coeff
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- 2. `Dt^2 uP` is dominated by `-2 * r_0^3 * uP` at `-3 * s0`, so `-3 * s0 ≤ (Dt^2 uP).orderTop`
  -- and `3 * s0 < 2 * M.m_t`:
  have hDt_uP : (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop) ∧
      (M.Dt (M.Dt uP)).coeff (-3 * s0) ≠ 0 := by
    have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
        (-(M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P + EuP).orderTop := by
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEuP)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ -3 * s1 + 0)).trans
          (orderTop_mul_ge (hr_pow3 1).1 hvP_nn)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1, s3] at hs13 hs1_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3P_nn)
    have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uP).orderTop := by
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * s0 ≤ (0 + -3 * s0) + 0)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_nn)
    have hdom_c : (-2 * (M.r 0) ^ 3 * uP).coeff (-3 * s0) = -2 * (κe 0) ^ 3 * A := by
      rw [hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
      have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huP_nn
      rw [add_zero, (hr_pow3 0).2] at hcm; rw [hcm]; dsimp only [κe, s0, A]; ring
    have hrew : M.Dt (M.Dt uP) = -2 * (M.r 0) ^ 3 * uP +
        (-(M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P + EuP) := by
      dsimp only [uP, vP, v3P] at hNP_u ⊢; rw [hNP_u]; ring
    have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hκe_ne 0))) huP0
  have h3s0_lt_2mt : 3 * s0 < 2 * M.m_t := by
    by_contra hge
    exact hDt_uP.2 (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -3 * s0 < 1 - 2 * M.m_t)).trans_le
        (hnorm.orderTop_Dt_sq_of_holo huP_nn)))
  -- 3. `Dt^2 uM` has `-s0 ≤ (Dt^2 uM).orderTop`, forcing `M.m_t = 2 * s0`:
  have hDt_uM_ge : ((-s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
    have hrew : M.Dt (M.Dt uM) =
        -2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * v3M + EuM := hNM_u
    rw [hrew]
    refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_)
      ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : -s0 ≤ 0)).trans hEuM)
    · rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : -s0 ≤ (0 + -3 * s0) + 2 * s0)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huM_ge)
    · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_lt_s0 ⊢; omega :
          -s0 ≤ -3 * s1 + 2 * s1)).trans
        (orderTop_mul_ge (hr_pow3 1).1 hvM_ge)
    · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1, s3] at hs13 hs1_lt_s0 ⊢; omega :
          -s0 ≤ -3 * s3 + 2 * s3)).trans
        (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
  have hmt_eq_2s0 : M.m_t = 2 * s0 := by
    by_contra hne
    obtain ⟨_, _, _, huM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne
      (by rw [huM_ord]; omega)
      (by rw [huM_ord]; exact Ne.symm hne)
    rw [huM_ord] at huM_Dt_ne
    exact huM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [s0] at h3s0_lt_2mt; omega :
          2 * (M.d 0).order - 2 * M.m_t < -s0)).trans_le hDt_uM_ge))
  -- 4. `Dt^2 vM` is dominated by `r_5^3 * wM` at `-3 * s0`, fixing `s0 = 2 * k`, `M.m_t = 4 * k`,
  -- and `(-(1/4)) * vM.coeff (2 * k) = (κe 5)^3 * D`:
  have hDt_vM : (((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop) ∧
      (M.Dt (M.Dt vM)).coeff (-3 * s0) = (κe 5) ^ 3 * D := by
    have hrem : ((1 - 3 * s0 : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega : 1 - 3 * s0 ≤ 0)).trans hEvM)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0]; omega :
            1 - 3 * s0 ≤ -3 * s0 + 2 * s0)).trans
          (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1] at hs1_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ (0 + -3 * s1) + 2 * s1)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 1).1) hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, s1, s3] at hs13 hs1_lt_s0 ⊢; omega :
            1 - 3 * s0 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
    have hr5_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
      have h := (hr_pow3 5).1; dsimp only [s0, s5] at hs50 ⊢; rwa [← hs50]
    have hdom_ge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM).orderTop := by
      rw [show (-3 * s0 : ℤ) = -3 * s0 + 0 by omega]; exact orderTop_mul_ge hr5_ge hwM_nn
    have hdom_c : ((M.r 5) ^ 3 * wM).coeff (-3 * s0) = (κe 5) ^ 3 * D := by
      have hcm := coeff_mul_at_sum_orderTop hr5_ge hwM_nn
      have hr5_c : ((M.r 5) ^ 3).coeff (-3 * s0) = (κe 5) ^ 3 := by
        have h := (hr_pow3 5).2; dsimp only [s0, s5, κe] at hs50 ⊢; rwa [← hs50]
      rw [add_zero, hr5_c] at hcm; exact hcm
    have hrew : M.Dt (M.Dt vM) = (M.r 5) ^ 3 * wM +
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM) := by
      dsimp only [uM, vM, v3M, wM] at hNM_v ⊢; rw [hNM_v]; ring
    have hge : ((-3 * s0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
  have hDt_vM_ne : (M.Dt (M.Dt vM)).coeff (-3 * s0) ≠ 0 := by
    rw [hDt_vM.2]; exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 5)) hwM0
  obtain ⟨_, hvM_Dt_ord, hvM_Dt_c, _⟩ := hnorm.order_Dt_sq_of_ne_m_t hvM_ne
    (by rw [hvM_ord]; omega)
    (by rw [hvM_ord, hmt_eq_2s0]; dsimp only [s0, s1] at hs1_lt_s0; omega)
  have hs0_2k : s0 = 2 * k := by
    have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hDt_vM.1, hDt_vM_ne⟩).2
    rw [hvM_Dt_ord, hvM_ord, hmt_eq_2s0] at ho
    dsimp only [s0, k] at ho ⊢; omega
  have hs5_2k : s5 = 2 * k := hs50.trans hs0_2k
  have hmt_4k : M.m_t = 4 * k := by rw [hmt_eq_2s0, hs0_2k]; ring
  let bv : κ := vM.coeff (2 * k)
  have hbv_ne : bv ≠ 0 := hvM_ne_c
  have hk_ne_κ : ((k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hbv_bal : -(4 : κ)⁻¹ * bv = (κe 5) ^ 3 * D := by
    rw [hvM_ord] at hvM_Dt_c
    change (M.Dt (M.Dt vM)).coeff (2 * k - 2 * M.m_t) =
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * k : ℤ) : κ) * (((2 * k - M.m_t : ℤ) : κ))) * bv at hvM_Dt_c
    rw [show (2 * k - 2 * M.m_t : ℤ) = -3 * s0 by omega, hDt_vM.2, hmt_4k] at hvM_Dt_c
    have hlam : ((((4 * k : ℤ) : κ)⁻¹) ^ 2 * ((2 * k : ℤ) : κ) * (((2 * k - 4 * k : ℤ) : κ))) =
        -(4 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]; ring
    rw [hlam] at hvM_Dt_c
    exact hvM_Dt_c.symm
  -- Notice `v3M.coeff (2 * k) = bv` since `v3M = vM - uM` and `4 * k ≤ uM.orderTop`!
  have hv3M_c_bv : v3M.coeff (2 * k) = bv := by
    rw [hv3M_eq, HahnSeries.coeff_sub,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [s0] at hs0_2k; omega :
              2 * k < 2 * (M.d 0).order)).trans_le huM_ge), sub_zero]
  have hB_bv : B * bv = ((κe 1)⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    rw [zero_add, hv_prod, (M.order_ZL_and_coeff 1).2] at hcm; exact hcm.symm
  have hBA_bv : (B - A) * bv = ((κe 3)⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hv3P_nn hv3M_ge
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    change (v3P * v3M).coeff (0 + 2 * s3) = v3P.coeff 0 * v3M.coeff (2 * s3) at hcm
    rw [zero_add, hv3P_0, ← hs13, hv3M_c_bv, hv3_prod] at hcm
    have hZ3c := (M.order_ZL_and_coeff 3).2
    change (M.ZL 3).coeff (2 * s3) = ((κe 3)⁻¹) ^ 2 at hZ3c
    rw [← hs13] at hZ3c
    exact hcm.symm.trans hZ3c
  -- 5. Show `(M.r 0).coeff (-k) = 0`:
  have huP_sub_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (uP - HahnSeries.C A).orderTop := by
    have h := hnorm.orderTop_sub_C_of_Dt_sq_ge huP_nn hDt_uP.1
    rwa [show min M.m_t (-3 * s0 + 2 * M.m_t) = 2 * k by omega] at h
  let tuM : LaurentSeries κ := HahnSeries.single (-4 * k) 1 * uM
  have htuM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by dsimp only [s0] at hs0_2k; omega :
        (0 : ℤ) ≤ -4 * k + 2 * (M.d 0).order)).trans (orderTop_mul_ge ?_ huM_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htuM_sub_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (tuM - HahnSeries.C (tuM.coeff 0)).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hj_neg : j < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le htuM_nn),
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    · by_cases hj0 : j = 0
      · subst hj0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [HahnSeries.coeff_single_of_ne hj0, sub_zero]
        dsimp only [tuM]
        rw [HahnSeries.coeff_single_mul, one_mul,
            show (j - -4 * k : ℤ) = j + 4 * k by omega]
        exact hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt_uM_ge
          (by omega : j + 4 * k < -s0 + 2 * M.m_t) (by omega) (by omega)
  have hZ0_eq : M.ZL 0 = HahnSeries.single (2 * (2 * k)) 1 * (uP * tuM) := by
    rw [← hu_prod]; dsimp only [tuM]
    calc uP * uM = (HahnSeries.single (4 * k) 1 * HahnSeries.single (-4 * k) 1) * (uP * uM) := by
          rw [HahnSeries.single_mul_single, mul_one,
              show (4 * k + -4 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (2 * (2 * k)) 1 * (uP * (HahnSeries.single (-4 * k) 1 * uM)) := by
          rw [show (2 * (2 * k) : ℤ) = 4 * k by ring]; ring
  obtain ⟨_, _, _, hδ0_1, hρ0_1, hrel0, hδ0_dec, _, hr0_coeff⟩ :=
    M.nontrue_edge_rel_series 0 (2 * k) uP tuM hs0_2k huP_nn htuM_nn huP0 hZ0_eq
  have hδ0_ge : ((2 * k : ℤ) : WithTop ℤ) ≤
      (HahnSeries.C (((M.r 0).coeff (-(2 * k))) ^ 2) * (uP * tuM) - 1).orderTop := by
    rw [hδ0_dec]
    refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
    · exact (WithTop.coe_le_coe.mpr (by omega : 2 * k ≤ 0 + 2 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) htuM_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 2 * k ≤ 0 + 2 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 2 * k ≤ (0 + 2 * k) + 2 * k)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge) htuM_sub_ge)
  have hρ0_ge := (rel_inv_sqrt_taylor (by omega : 1 ≤ 2 * k) hδ0_ge hρ0_1 hrel0).1
  have hr0_mk0 : (M.r 0).coeff (-k) = 0 := by
    rw [show (-k : ℤ) = -(2 * k) + k by omega, hr0_coeff k (by omega),
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : k < 2 * k)).trans_le hρ0_ge), mul_zero]
  -- 6. Compute `d1 := wP.coeff (5 * k)` from `Dt^2 wP` at `-3 * k`, and `(M.r 5).coeff (-k)`:
  have hDt_wM_ge : ((-6 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wM)).orderTop := by
    rw [hNM_w]
    refine orderTop_add_ge (orderTop_sub_ge (orderTop_add_ge ?_ ?_) ?_)
      ((WithTop.coe_le_coe.mpr (by omega : -6 * k ≤ 0)).trans hEwM)
    · exact (WithTop.coe_le_coe.mpr (by dsimp only [s1, k]; omega :
          -6 * k ≤ -3 * (M.d 1).order + 2 * (M.d 1).order)).trans
        (orderTop_mul_ge (hr_pow3 1).1 hvM_ge)
    · exact (WithTop.coe_le_coe.mpr (by dsimp only [s1, s3, k] at hs13 ⊢; omega :
          -6 * k ≤ -3 * (M.d 3).order + 2 * (M.d 3).order)).trans
        (orderTop_mul_ge (hr_pow3 3).1 hv3M_ge)
    · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [s5] at hs5_2k; omega :
          -6 * k ≤ (0 + -3 * (M.d 5).order) + 0)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 5).1) hwM_nn)
  have hwM_sub_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (wM - HahnSeries.C D).orderTop := by
    have h := hnorm.orderTop_sub_C_of_Dt_sq_ge hwM_nn hDt_wM_ge
    rwa [show min M.m_t (-6 * k + 2 * M.m_t) = 2 * k by omega] at h
  have hDt_wP : (((-3 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop) ∧
      (M.Dt (M.Dt wP)).coeff (-3 * k) = (κe 1) ^ 3 * B + (κe 3) ^ 3 * (B - A) := by
    have hrem : ((-2 * k : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 5) ^ 3 * wP + EwP).orderTop :=
      orderTop_add_ge
        (by rw [hneg2]
            exact (WithTop.coe_le_coe.mpr (by dsimp only [s5] at hs5_2k; omega :
                -2 * k ≤ (0 + -3 * (M.d 5).order) + 2 * (M.d 5).order)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 5).1) hwP_ge))
        ((WithTop.coe_le_coe.mpr (by omega : -2 * k ≤ 0)).trans hEwP)
    have h1g : ((-3 * k : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3 * vP).orderTop := by
      rw [show (-3 * k : ℤ) = -3 * (M.d 1).order + 0 by dsimp only [k]; omega]
      exact orderTop_mul_ge (hr_pow3 1).1 hvP_nn
    have h3g : ((-3 * k : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * v3P).orderTop := by
      rw [show (-3 * k : ℤ) = -3 * (M.d 3).order + 0 by dsimp only [s1, s3, k] at hs13 ⊢; omega]
      exact orderTop_mul_ge (hr_pow3 3).1 hv3P_nn
    have h1c : ((M.r 1) ^ 3 * vP).coeff (-3 * k) = (κe 1) ^ 3 * B := by
      have hcm := coeff_mul_at_sum_orderTop (hr_pow3 1).1 hvP_nn
      rw [add_zero, (hr_pow3 1).2] at hcm; exact hcm
    have h3c : ((M.r 3) ^ 3 * v3P).coeff (-3 * k) = (κe 3) ^ 3 * (B - A) := by
      have hcm := coeff_mul_at_sum_orderTop (hr_pow3 3).1 hv3P_nn
      have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
      rw [add_zero, (hr_pow3 3).2, hv3P_0] at hcm
      dsimp only [s1, s3, k, κe] at hs13 hcm ⊢; rwa [hs13]
    have hrew : M.Dt (M.Dt wP) = ((M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P) +
        (-2 * (M.r 5) ^ 3 * wP + EwP) := by
      dsimp only [wP, vP, v3P] at hNP_w ⊢; rw [hNP_w]; ring
    have hge : ((-3 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop := by
      rw [hrew]; exact orderTop_add_ge (orderTop_add_ge h1g h3g)
        ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, HahnSeries.coeff_add, h1c, h3c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * k < -2 * k)).trans_le hrem), add_zero]
  let d1 : κ := wP.coeff (5 * k)
  have hd1_bal : (5 : κ) * (16 : κ)⁻¹ * d1 = (κe 1 + κe 3) * bv⁻¹ := by
    have hc := hnorm.coeff_Dt_sq wP (-3 * k)
    rw [hDt_wP.2, hmt_4k,
        show (-3 * k + 2 * (4 * k) : ℤ) = 5 * k by omega,
        show (-3 * k + 4 * k : ℤ) = k by omega] at hc
    have hlam : ((((4 * k : ℤ) : κ)⁻¹) ^ 2 * ((5 * k : ℤ) : κ) * ((k : ℤ) : κ)) =
        (5 : κ) * (16 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]; ring
    rw [hlam] at hc
    have hk1B : (κe 1) ^ 3 * B = κe 1 * bv⁻¹ := by
      apply mul_right_cancel₀ hbv_ne
      rw [mul_assoc, hB_bv, mul_assoc, inv_mul_cancel₀ hbv_ne]
      have hi1 : κe 1 * (κe 1)⁻¹ = 1 := mul_inv_cancel₀ (hκe_ne 1)
      calc (κe 1) ^ 3 * ((κe 1)⁻¹) ^ 2 = (κe 1 * (κe 1)⁻¹) ^ 2 * κe 1 := by ring
        _ = κe 1 * 1 := by rw [hi1]; ring
    have hk3B : (κe 3) ^ 3 * (B - A) = κe 3 * bv⁻¹ := by
      apply mul_right_cancel₀ hbv_ne
      rw [mul_assoc, hBA_bv, mul_assoc, inv_mul_cancel₀ hbv_ne]
      have hi3 : κe 3 * (κe 3)⁻¹ = 1 := mul_inv_cancel₀ (hκe_ne 3)
      calc (κe 3) ^ 3 * ((κe 3)⁻¹) ^ 2 = (κe 3 * (κe 3)⁻¹) ^ 2 * κe 3 := by ring
        _ = κe 3 * 1 := by rw [hi3]; ring
    rw [hk1B, hk3B] at hc
    dsimp only [d1]; linear_combination -hc
  let twP : LaurentSeries κ := HahnSeries.single (-4 * k) 1 * wP
  have htwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ twP.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by dsimp only [s5] at hs5_2k; omega :
        (0 : ℤ) ≤ -4 * k + 2 * (M.d 5).order)).trans (orderTop_mul_ge ?_ hwP_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  let d0 : κ := twP.coeff 0
  have htwP_sub_ge : ((k : ℤ) : WithTop ℤ) ≤ (twP - HahnSeries.C d0).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hj_neg : j < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le htwP_nn),
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    · by_cases hj0 : j = 0
      · subst hj0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [HahnSeries.coeff_single_of_ne hj0, sub_zero]
        dsimp only [twP]
        rw [HahnSeries.coeff_single_mul, one_mul,
            show (j - -4 * k : ℤ) = j + 4 * k by omega]
        exact hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt_wP.1
          (by omega : j + 4 * k < -3 * k + 2 * M.m_t) (by omega) (by omega)
  have htwP_ck : (twP - HahnSeries.C d0).coeff k = d1 := by
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
        sub_zero]
    dsimp only [twP, d1]
    rw [HahnSeries.coeff_single_mul, one_mul, show (k - -4 * k : ℤ) = 5 * k by omega]
  have hZ5_eq : M.ZL 5 = HahnSeries.single (2 * (2 * k)) 1 * (wM * twP) := by
    rw [← hw_prod]; dsimp only [twP]
    calc wP * wM = (HahnSeries.single (4 * k) 1 * HahnSeries.single (-4 * k) 1) * (wP * wM) := by
          rw [HahnSeries.single_mul_single, mul_one,
              show (4 * k + -4 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (2 * (2 * k)) 1 * (wM * (HahnSeries.single (-4 * k) 1 * wP)) := by
          rw [show (2 * (2 * k) : ℤ) = 4 * k by ring]; ring
  obtain ⟨_, hd0_ne, hDd0, _, hρ5_1, hrel5, hδ5_dec, _, hr5_coeff⟩ :=
    M.nontrue_edge_rel_series 5 (2 * k) wM twP hs5_2k hwM_nn htwP_nn hwM0 hZ5_eq
  let κ5' : κ := (M.r 5).coeff (-(2 * k))
  have hκ5'_eq : κ5' = κe 5 := by dsimp only [κ5', κe]; dsimp only [s5] at hs5_2k; rw [hs5_2k]
  let δ5 : LaurentSeries κ := HahnSeries.C (κ5' ^ 2) * (wM * twP) - 1
  let ρ5 : LaurentSeries κ := HahnSeries.C (κ5'⁻¹) * HahnSeries.single (2 * k) 1 * M.r 5 - 1
  have hδ5_rem : ((2 * k : ℤ) : WithTop ℤ) ≤
      (HahnSeries.C (D⁻¹) * (wM - HahnSeries.C D) +
        HahnSeries.C (κ5' ^ 2) * (wM - HahnSeries.C D) * (twP - HahnSeries.C d0)).orderTop :=
    orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (by omega : 2 * k ≤ 0 + 2 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) hwM_sub_ge))
      ((WithTop.coe_le_coe.mpr (by omega : 2 * k ≤ (0 + 2 * k) + k)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hwM_sub_ge) htwP_sub_ge))
  have hδ5_ge : ((k : ℤ) : WithTop ℤ) ≤ δ5.orderTop := by
    change ((k : ℤ) : WithTop ℤ) ≤ δ5.orderTop
    rw [show δ5 = HahnSeries.C (d0⁻¹) * (twP - HahnSeries.C d0) +
        (HahnSeries.C (D⁻¹) * (wM - HahnSeries.C D) +
          HahnSeries.C (κ5' ^ 2) * (wM - HahnSeries.C D) * (twP - HahnSeries.C d0)) by
      dsimp only [δ5, D, d0] at hδ5_dec ⊢; rw [hδ5_dec]; ring]
    exact orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (by omega : k ≤ 0 + k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) htwP_sub_ge))
      ((WithTop.coe_le_coe.mpr (by omega : k ≤ 2 * k)).trans hδ5_rem)
  have hδ5_ck : δ5.coeff k = d0⁻¹ * d1 := by
    rw [show δ5 = HahnSeries.C (d0⁻¹) * (twP - HahnSeries.C d0) +
        (HahnSeries.C (D⁻¹) * (wM - HahnSeries.C D) +
          HahnSeries.C (κ5' ^ 2) * (wM - HahnSeries.C D) * (twP - HahnSeries.C d0)) by
      dsimp only [δ5, D, d0] at hδ5_dec ⊢; rw [hδ5_dec]; ring,
      HahnSeries.coeff_add,
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : k < 2 * k)).trans_le hδ5_rem), add_zero,
      HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, htwP_ck]
  have hρ5_lin := (rel_inv_sqrt_taylor hk_pos hδ5_ge hρ5_1 hrel5).2.1
  have hρ5_ck : ρ5.coeff k = -(2 : κ)⁻¹ * (d0⁻¹ * d1) := by
    have hc0 : (ρ5 + HahnSeries.C ((2 : κ)⁻¹) * δ5).coeff k = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : k < 2 * k)).trans_le hρ5_lin)
    rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ5_ck] at hc0
    linear_combination hc0
  have hr5_mk : (M.r 5).coeff (-k) = (2 : κ) * (5 : κ)⁻¹ * (κe 1 + κe 3) := by
    have hrc := hr5_coeff k (by omega)
    rw [show (-(2 * k) + k : ℤ) = -k by omega] at hrc
    change (M.r 5).coeff (-k) = κ5' * ρ5.coeff k at hrc
    rw [hrc, hρ5_ck, hκ5'_eq]
    change D * d0 = (κ5'⁻¹) ^ 2 at hDd0
    rw [hκ5'_eq] at hDd0
    have hd0_inv : d0⁻¹ = (κe 5) ^ 2 * D := by
      apply mul_right_cancel₀ hd0_ne
      dsimp only [d0] at hDd0 ⊢
      rw [inv_mul_cancel₀ hd0_ne, mul_assoc, hDd0, ← mul_pow,
          mul_inv_cancel₀ (hκe_ne 5), one_pow]
    rw [hd0_inv]
    apply mul_left_cancel₀ hbv_ne
    have hbv_inv : bv * bv⁻¹ = 1 := mul_inv_cancel₀ hbv_ne
    linear_combination
      -(8 : κ) * (5 : κ)⁻¹ * (κe 5) ^ 3 * D * bv * hd1_bal +
      (8 : κ) * (5 : κ)⁻¹ * (κe 1 + κe 3) * hbv_bal -
      (8 : κ) * (5 : κ)⁻¹ * (κe 1 + κe 3) * (κe 5) ^ 3 * D * hbv_inv
  -- 7. Evaluate `M.hr_sum` at `-k`: `(7/5) * (κe 1 + κe 3) = 0 → κe 3 = -κe 1 → A = 0`!
  have hsum_mk := congrArg (fun f : LaurentSeries κ => f.coeff (-k)) M.hr_sum
  have hrhs_mk : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-k) = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  have ho0 : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-k) = 0 := fun e he0 => by
    have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, he0, neg_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -k < 0)).trans_le hge)
  have hr3_mk : (M.r 3).coeff (-k) = κe 3 := by dsimp only [κe, k, s1, s3] at hs13 ⊢; rw [hs13]
  rw [Fin.sum_univ_six] at hsum_mk
  simp only [HahnSeries.coeff_add, hr0_mk0, ho0 2 hn2, hr3_mk, ho0 4 hn4, hr5_mk, hrhs_mk] at hsum_mk
  change 0 + κe 1 + 0 + κe 3 + 0 + (2 : κ) * (5 : κ)⁻¹ * (κe 1 + κe 3) = 0 at hsum_mk
  have hκ3_eq : κe 3 = -κe 1 := by
    have h7 : (7 : κ) * (5 : κ)⁻¹ * (κe 1 + κe 3) = 0 := by linear_combination hsum_mk
    have h13 : κe 1 + κe 3 = 0 :=
      (mul_eq_zero.mp h7).resolve_left (by norm_num)
    linear_combination h13
  have hinv_sq_eq : ((κe 3)⁻¹) ^ 2 = ((κe 1)⁻¹) ^ 2 := by
    rw [hκ3_eq, ← neg_one_mul (κe 1), mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num]; ring
  have hA0 : A = 0 := by
    apply mul_right_cancel₀ hbv_ne
    rw [zero_mul]
    linear_combination hB_bv - hBA_bv - hinv_sq_eq
  exact huP0 hA0

end FourZerosPartIIU

/-! ## 4. Part II.E1 & II.E2: Uniform Attached Triangle with `sq = sp` or `3 * sp < 2 * M.m_t` (`saari_equal_mass.tex:3814–3867`, `0 sorry`) -/

section FourZerosPartIILow

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

set_option maxHeartbeats 1200000 in
/-- Excludes a uniform attached triangle (`s0 = s1 = s3 = sp`, `s5 = sq`, `s2 = s4 = 0`,
distinct limiting positions) when `sq = sp` or (`sq < sp` and `3 * sp < 2 * M.m_t`)
(`saari_equal_mass.tex:3816–3867`, `0 sorry`). -/
private lemma no_attached_triangle_uniform_low (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (_hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (_hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (hs10 : (M.d 1).order = (M.d 0).order)
    (hs30 : (M.d 3).order = (M.d 0).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hv3P0 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0)
    (hcase : (M.d 5).order = (M.d 0).order ∨
      ((M.d 5).order < (M.d 0).order ∧ 3 * (M.d 0).order < 2 * M.m_t)) : False := by
  obtain ⟨EuP, EvP, _, EwP, _, EuM, EvM, _, _, _,
    hEuP, hEvP, _, hEwP, _, hEuM, hEvM, _, _, _,
    ⟨hNP_u, hNP_v, _, hNP_w, _⟩, ⟨hNM_u, hNM_v, _, _, _⟩⟩ := M.att_newton_split_pm hn2 hn4
  let sp := (M.d 0).order; let sq := (M.d 5).order
  have hsp_pos : 1 ≤ sp := hz0
  have hsq_pos : 1 ≤ sq := hz5
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let v3P := M.qP 2 - M.qP 1; let v3M := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  have hv3P_eq : v3P = vP - uP := by dsimp only [v3P, vP, uP]; ring
  have hv3M_eq : v3M = vM - uM := by dsimp only [v3M, vM, uM]; ring
  let A : κ := uP.coeff 0; let B : κ := vP.coeff 0; let D : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hv3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, huP0⟩
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hv3P_ne, hv3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3P_nn, hv3P0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hv3_prod : v3P * v3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hw_prod : wP * wM = M.ZL 5 := (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨huM_ge, huM_c⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 (hZ_ge 0) hu_prod
  obtain ⟨hvM_ge0, hvM_c⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hv3M_ge0, hv3M_c⟩ := orderTop_and_coeff_of_mul_eq hv3P_ne hv3P_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, hwP_c⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 5)
    (by rw [mul_comm]; exact hw_prod)
  rw [sub_zero] at huM_ge huM_c hvM_ge0 hvM_c hv3M_ge0 hv3M_c hwP_ge hwP_c
  have hvM_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rwa [hs10] at hvM_ge0
  have hv3M_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ v3M.orderTop := by rwa [hs30] at hv3M_ge0
  let κ0 : κ := (M.r 0).coeff (-sp)
  let κ1 : κ := (M.r 1).coeff (-sp)
  let κ3 : κ := (M.r 3).coeff (-sp)
  let κ5 : κ := (M.r 5).coeff (-sq)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp only [κ0, sp]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp only [κ1, sp]; rw [← hs10, ← (M.order_r_and_coeff 1).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp only [κ3, sp]; rw [← hs30, ← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ5_ne : κ5 ≠ 0 := by
    dsimp only [κ5, sq]; rw [← (M.order_r_and_coeff 5).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 5)
  let au : κ := uM.coeff (2 * sp)
  let bv : κ := vM.coeff (2 * sp)
  let cv : κ := v3M.coeff (2 * sp)
  let dw : κ := wP.coeff (2 * sq)
  have hA_au : A * au = (κ0⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop huP_nn huM_ge
    rw [zero_add, hu_prod, (M.order_ZL_and_coeff 0).2] at hcm; exact hcm.symm
  have hB_bv : B * bv = (κ1⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    have hZ1 := (M.order_ZL_and_coeff 1).2
    rw [hs10] at hZ1
    rw [zero_add, hv_prod] at hcm
    exact hcm.symm.trans hZ1
  have hBA_cv : (B - A) * cv = (κ3⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hv3P_nn hv3M_ge
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    have hZ3 := (M.order_ZL_and_coeff 3).2
    rw [hs30] at hZ3
    rw [zero_add, hv3P_0, hv3_prod] at hcm
    exact hcm.symm.trans hZ3
  have hdw_D : dw * D = (κ5⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hwP_ge hwM_nn
    rw [add_zero, hw_prod, (M.order_ZL_and_coeff 5).2] at hcm; exact hcm.symm
  have hau_ne : au ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hA_au; exact pow_ne_zero 2 (inv_ne_zero hκ0_ne) hA_au.symm
  have hbv_ne : bv ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hB_bv; exact pow_ne_zero 2 (inv_ne_zero hκ1_ne) hB_bv.symm
  have hcv_ne : cv ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hBA_cv; exact pow_ne_zero 2 (inv_ne_zero hκ3_ne) hBA_cv.symm
  have hdw_ne : dw ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdw_D; exact pow_ne_zero 2 (inv_ne_zero hκ5_ne) hdw_D.symm
  obtain ⟨huM_ne, huM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huM_ge, hau_ne⟩
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hbv_ne⟩
  obtain ⟨hwP_ne, hwP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_ge, hdw_ne⟩
  have hr_pow3 := M.r_pow3_orderTop_and_coeff
  have hr0_3 := hr_pow3 0
  have hr1_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
      ((M.r 1) ^ 3).coeff (-3 * sp) = κ1 ^ 3 := by
    have h := hr_pow3 1; rwa [hs10] at h
  have hr3_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
      ((M.r 3) ^ 3).coeff (-3 * sp) = κ3 ^ 3 := by
    have h := hr_pow3 3; rwa [hs30] at h
  have hr5_3 := hr_pow3 5
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- `-sp ≤ (Dt^2 uM).orderTop` holds unconditionally:
  have hDt_uM_ge : ((-sp : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
    rw [hNM_u]
    refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_)
      ((WithTop.coe_le_coe.mpr (by omega : -sp ≤ 0)).trans hEuM)
    · rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ (0 + -3 * sp) + 2 * sp)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huM_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ -3 * sp + 2 * sp)).trans
        (orderTop_mul_ge hr1_3.1 hvM_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ -3 * sp + 2 * sp)).trans
        (orderTop_mul_ge hr3_3.1 hv3M_ge)
  -- Also whenever `-3 * sq < -sp` (`sp < 3 * sq`), `r_5^3 * wM` uniquely dominates `Dt^2 vM` at `-3 * sq`:
  have hDt_vM_of_sq : sp < 3 * sq →
      (((-3 * sq : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop) ∧
      (M.Dt (M.Dt vM)).coeff (-3 * sq) = κ5 ^ 3 * D := fun hsp_lt => by
    have hrem : ((-3 * sq + 1 : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ 0)).trans hEvM)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr0_3.1 huM_ge)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ (0 + -3 * sp) + 2 * sp)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_3.1) hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr3_3.1 hv3M_ge)
    have hdom_ge : ((-3 * sq : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM).orderTop := by
      rw [show (-3 * sq : ℤ) = -3 * sq + 0 by omega]; exact orderTop_mul_ge hr5_3.1 hwM_nn
    have hdom_c : ((M.r 5) ^ 3 * wM).coeff (-3 * sq) = κ5 ^ 3 * D := by
      have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwM_nn
      rw [add_zero, hr5_3.2] at hcm; exact hcm
    have hrew : M.Dt (M.Dt vM) = (M.r 5) ^ 3 * wM +
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM) := by
      dsimp only [uM, vM, v3M, wM] at hNM_v ⊢; rw [hNM_v]; ring
    have hge : ((-3 * sq : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
  rcases hcase with hsq_eq | ⟨hsq_lt, h3sp_lt⟩
  · -- Subcase II.E1 (`sq = sp`):
    obtain ⟨hvM_Dt_ge, hvM_Dt_c⟩ := hDt_vM_of_sq (by dsimp only [sp, sq]; omega)
    have hvM_Dt_ne : (M.Dt (M.Dt vM)).coeff (-3 * sq) ≠ 0 := by
      rw [hvM_Dt_c]; exact mul_ne_zero (pow_ne_zero 3 hκ5_ne) hwM0
    have h2sp_ne_mt : 2 * sp ≠ M.m_t := fun heq => by
      have hvM_mt : ((M.m_t : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rw [← heq]; exact hvM_ge
      have hge := hnorm.orderTop_Dt_sq_of_ge_m_t' hvM_mt
      exact hvM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sp, sq] at heq ⊢; omega :
            -3 * sq < 1 - M.m_t)).trans_le hge))
    obtain ⟨_, hvM_Dt_ord, _, _⟩ := hnorm.order_Dt_sq_of_ne_m_t hvM_ne
      (by rw [hvM_ord]; omega) (by rw [hvM_ord]; exact h2sp_ne_mt)
    have h5sp_eq : 2 * sp - 2 * M.m_t = -3 * sq := by
      have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_Dt_ge, hvM_Dt_ne⟩).2
      rw [hvM_Dt_ord, hvM_ord] at ho; exact ho
    obtain ⟨_, _, _, huM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne
      (by rw [huM_ord]; omega) (by rw [huM_ord]; exact h2sp_ne_mt)
    rw [huM_ord] at huM_Dt_ne
    exact huM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [sp, sq] at h5sp_eq ⊢; omega :
          2 * (M.d 0).order - 2 * M.m_t < -sp)).trans_le hDt_uM_ge))
  · -- Subcase II.E2 (`sq < sp` and `3 * sp < 2 * M.m_t`):
    -- 1) `M.m_t = 2 * sp` from `hDt_uM_ge`:
    have hmt_eq_2sp : M.m_t = 2 * sp := by
      by_contra hne
      obtain ⟨_, _, _, huM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne
        (by rw [huM_ord]; omega) (by rw [huM_ord]; exact Ne.symm hne)
      rw [huM_ord] at huM_Dt_ne
      exact huM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sp] at h3sp_lt ⊢; omega :
            2 * (M.d 0).order - 2 * M.m_t < -sp)).trans_le hDt_uM_ge))
    -- 2) `3 * sq < 2 * sp` (from `Dt^2 vM`) and `sp ≤ 2 * sq` (from `Dt^2 wP`):
    have hDt_wP_ge : ((-3 * sp : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop := by
      rw [hNP_w]
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_add_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ 0)).trans hEwP)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr1_3.1 hvP_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr3_3.1 hv3P_nn)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [sp, sq]; omega :
            -3 * sp ≤ (0 + -3 * sq) + 2 * sq)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwP_ge)
    obtain ⟨_, hwP_Dt_ord, hwP_Dt_c, hwP_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t hwP_ne
      (by rw [hwP_ord]; omega) (by rw [hwP_ord, hmt_eq_2sp]; dsimp only [sp, sq]; omega)
    rw [hwP_ord] at hwP_Dt_ord hwP_Dt_c hwP_Dt_ne
    have hsp_le_2sq : sp ≤ 2 * sq := by
      by_contra hlt
      exact hwP_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sp, sq] at hmt_eq_2sp hlt ⊢; omega :
            2 * (M.d 5).order - 2 * M.m_t < -3 * sp)).trans_le hDt_wP_ge))
    have h3sq_lt_2sp : 3 * sq < 2 * sp := by
      by_contra hge
      obtain ⟨_, hvM_Dt_c⟩ := hDt_vM_of_sq (by omega)
      have hvM_mt : ((M.m_t : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rw [hmt_eq_2sp]; exact hvM_ge
      have hvM_ge_lhs := hnorm.orderTop_Dt_sq_of_ge_m_t' hvM_mt
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * sq < 1 - M.m_t)).trans_le hvM_ge_lhs)
      rw [hvM_Dt_c] at hc0
      exact mul_ne_zero (pow_ne_zero 3 hκ5_ne) hwM0 hc0
    -- 3) Set `h := 2 * sp - 3 * sq ≥ 1` (`h < sp`, `2 * h ≤ sp`):
    let h : ℤ := 2 * sp - 3 * sq
    have hh_pos : 1 ≤ h := by omega
    have hh_lt_sp : h < sp := by omega
    -- Coefficient `γ := vM.coeff (2 * sp + h)` satisfies `Λγ * γ = κ5^3 * D`:
    obtain ⟨hvM_Dt_ge, hvM_Dt_c⟩ := hDt_vM_of_sq (by omega)
    let γ : κ := vM.coeff (2 * sp + h)
    let Λγ : κ := ((((2 * sp : ℤ) : κ)⁻¹) ^ 2 * (((2 * sp + h : ℤ) : κ)) * ((h : ℤ) : κ))
    have hΛγ_ne : Λγ ≠ 0 := by
      dsimp only [Λγ]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
          (Int.cast_ne_zero.mpr (by omega)))
        (Int.cast_ne_zero.mpr (by omega))
    have hγ_bal : Λγ * γ = κ5 ^ 3 * D := by
      have hc := hnorm.coeff_Dt_sq vM (-3 * sq)
      rw [hvM_Dt_c, hmt_eq_2sp,
          show (-3 * sq + 2 * (2 * sp) : ℤ) = 2 * sp + h by omega,
          show (-3 * sq + 2 * sp : ℤ) = h by omega] at hc
      exact hc.symm
    -- Vanishing gaps on `uP, vP, v3P` (`sp ≤ (eP - C (eP 0)).orderTop`) and `tuM` (`sp ≤ (tuM - C au).orderTop`):
    have hDt_uP_ge : ((-3 * sp : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
      rw [hNP_u]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ 0)).trans hEuP)
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ (0 + -3 * sp) + 0)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huP_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr1_3.1 hvP_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr3_3.1 hv3P_nn)
    have hDt_vP_ge : ((-3 * sp : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vP)).orderTop := by
      rw [hNP_v]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ 0)).trans hEvP)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr0_3.1 huP_nn)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ (0 + -3 * sp) + 0)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_3.1) hvP_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sp ≤ -3 * sp + 0)).trans
          (orderTop_mul_ge hr3_3.1 hv3P_nn)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [sp, sq] at hsq_lt ⊢; omega :
            -3 * sp ≤ -3 * sq + 2 * sq)).trans
          (orderTop_mul_ge hr5_3.1 hwP_ge)
    have huP_sub_ge : ((sp : ℤ) : WithTop ℤ) ≤ (uP - HahnSeries.C A).orderTop := by
      have hm := hnorm.orderTop_sub_C_of_Dt_sq_ge huP_nn hDt_uP_ge
      rwa [show min M.m_t (-3 * sp + 2 * M.m_t) = sp by omega] at hm
    have hvP_sub_ge : ((sp : ℤ) : WithTop ℤ) ≤ (vP - HahnSeries.C B).orderTop := by
      have hm := hnorm.orderTop_sub_C_of_Dt_sq_ge hvP_nn hDt_vP_ge
      rwa [show min M.m_t (-3 * sp + 2 * M.m_t) = sp by omega] at hm
    have hv3P_sub_ge : ((sp : ℤ) : WithTop ℤ) ≤ (v3P - HahnSeries.C (v3P.coeff 0)).orderTop := by
      have hv30 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
      rw [hv30, hv3P_eq, map_sub,
          show vP - uP - (HahnSeries.C B - HahnSeries.C A) =
            (vP - HahnSeries.C B) - (uP - HahnSeries.C A) by ring]
      exact orderTop_sub_ge hvP_sub_ge huP_sub_ge
    let tuM : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * uM
    let tvM : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * vM
    let tv3M : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * v3M
    have htuM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuM.orderTop := by
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
        (orderTop_mul_ge ?_ huM_ge); rw [HahnSeries.orderTop_single one_ne_zero]
    have htvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tvM.orderTop := by
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
        (orderTop_mul_ge ?_ hvM_ge); rw [HahnSeries.orderTop_single one_ne_zero]
    have htv3M_nn : ((0 : ℤ) : WithTop ℤ) ≤ tv3M.orderTop := by
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
        (orderTop_mul_ge ?_ hv3M_ge); rw [HahnSeries.orderTop_single one_ne_zero]
    have htuM_c0 : tuM.coeff 0 = au := by
      dsimp only [tuM, au]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
    have htvM_c0 : tvM.coeff 0 = bv := by
      dsimp only [tvM, bv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
    have htv3M_c0 : tv3M.coeff 0 = cv := by
      dsimp only [tv3M, cv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
    have htuM_sub_ge : ((sp : ℤ) : WithTop ℤ) ≤ (tuM - HahnSeries.C au).orderTop := by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro j hj
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
      by_cases hj_neg : j < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le htuM_nn),
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · by_cases hj0 : j = 0
        · subst hj0; rw [htuM_c0, HahnSeries.coeff_single_same, sub_self]
        · rw [HahnSeries.coeff_single_of_ne hj0, sub_zero]
          dsimp only [tuM]
          rw [HahnSeries.coeff_single_mul, one_mul, show (j - -2 * sp : ℤ) = j + 2 * sp by omega]
          exact hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt_uM_ge
            (by omega : j + 2 * sp < -sp + 2 * M.m_t) (by omega) (by omega)
    let EM : LaurentSeries κ := tvM - HahnSeries.C bv
    have hEM_ge : ((h : ℤ) : WithTop ℤ) ≤ EM.orderTop := by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro j hj
      dsimp only [EM]
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
      by_cases hj_neg : j < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le htvM_nn),
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · by_cases hj0 : j = 0
        · subst hj0; rw [htvM_c0, HahnSeries.coeff_single_same, sub_self]
        · rw [HahnSeries.coeff_single_of_ne hj0, sub_zero]
          dsimp only [tvM]
          rw [HahnSeries.coeff_single_mul, one_mul, show (j - -2 * sp : ℤ) = j + 2 * sp by omega]
          exact hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hvM_Dt_ge
            (by omega : j + 2 * sp < -3 * sq + 2 * M.m_t) (by omega) (by omega)
    have hEM_ch : EM.coeff h = γ := by
      dsimp only [EM, tvM, γ]
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
          sub_zero, HahnSeries.coeff_single_mul, one_mul,
          show (h - -2 * sp : ℤ) = 2 * sp + h by omega]
    have htv3M_sub_eq : (tv3M - HahnSeries.C cv) - EM = -(tuM - HahnSeries.C au) := by
      have hcv_eq : cv = bv - au := by dsimp only [cv, bv, au]; rw [hv3M_eq, HahnSeries.coeff_sub]
      dsimp only [tv3M, tvM, tuM, EM]
      rw [hv3M_eq, hcv_eq, map_sub]; ring
    -- Relative series `(δe, ρe)` for `e ∈ {0, 1, 3}`:
    have hS_sp : ∀ e0 e1 : LaurentSeries κ,
        e0 * e1 = HahnSeries.single (2 * sp) 1 * (e0 * (HahnSeries.single (-2 * sp) 1 * e1)) := by
      intro e0 e1
      calc e0 * e1 = (HahnSeries.single (2 * sp) 1 * HahnSeries.single (-2 * sp) 1) * (e0 * e1) := by
            rw [HahnSeries.single_mul_single, mul_one,
                show (2 * sp + -2 * sp : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
        _ = HahnSeries.single (2 * sp) 1 * (e0 * (HahnSeries.single (-2 * sp) 1 * e1)) := by ring
    obtain ⟨_, _, _, _, hρ0_1, hrel0, hδ0_dec, _, hr0_coeff⟩ :=
      M.nontrue_edge_rel_series 0 sp uP tuM rfl huP_nn htuM_nn huP0
        (hu_prod.symm.trans (hS_sp uP uM))
    obtain ⟨_, _, _, _, hρ1_1, hrel1, hδ1_dec, hr1_rew, hr1_coeff⟩ :=
      M.nontrue_edge_rel_series 1 sp vP tvM hs10 hvP_nn htvM_nn hvP0
        (hv_prod.symm.trans (hS_sp vP vM))
    obtain ⟨_, _, _, _, hρ3_1, hrel3, hδ3_dec, hr3_rew, hr3_coeff⟩ :=
      M.nontrue_edge_rel_series 3 sp v3P tv3M hs30 hv3P_nn htv3M_nn hv3P0
        (hv3_prod.symm.trans (hS_sp v3P v3M))
    let δ0 : LaurentSeries κ := HahnSeries.C (κ0 ^ 2) * (uP * tuM) - 1
    let ρ0 : LaurentSeries κ := HahnSeries.C (κ0⁻¹) * HahnSeries.single sp 1 * M.r 0 - 1
    let δ1 : LaurentSeries κ := HahnSeries.C (κ1 ^ 2) * (vP * tvM) - 1
    let ρ1 : LaurentSeries κ := HahnSeries.C (κ1⁻¹) * HahnSeries.single sp 1 * M.r 1 - 1
    let δ3 : LaurentSeries κ := HahnSeries.C (κ3 ^ 2) * (v3P * tv3M) - 1
    let ρ3 : LaurentSeries κ := HahnSeries.C (κ3⁻¹) * HahnSeries.single sp 1 * M.r 3 - 1
    have hδ0_sp : ((sp : ℤ) : WithTop ℤ) ≤ δ0.orderTop := by
      rw [show δ0 = HahnSeries.C (au⁻¹) * (tuM - HahnSeries.C au) +
          HahnSeries.C (A⁻¹) * (uP - HahnSeries.C A) +
          HahnSeries.C (κ0 ^ 2) * (uP - HahnSeries.C A) * (tuM - HahnSeries.C au) by
        dsimp only [δ0, κ0, A] at hδ0_dec ⊢; rw [htuM_c0] at hδ0_dec; exact hδ0_dec]
      exact orderTop_add_ge
        (orderTop_add_ge
          ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) htuM_sub_ge))
          ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge)))
        ((WithTop.coe_le_coe.mpr (by omega : sp ≤ (0 + sp) + sp)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge) htuM_sub_ge))
    have hρ0_sp := (rel_inv_sqrt_taylor hsp_pos hδ0_sp hρ0_1 hrel0).1
    have hδ1_rem : ((sp : ℤ) : WithTop ℤ) ≤ (δ1 - HahnSeries.C (bv⁻¹) * EM).orderTop := by
      have hrew : δ1 - HahnSeries.C (bv⁻¹) * EM =
          HahnSeries.C (B⁻¹) * (vP - HahnSeries.C B) +
          HahnSeries.C (κ1 ^ 2) * (vP - HahnSeries.C B) * EM := by
        dsimp only [δ1, κ1, B, EM] at hδ1_dec ⊢
        rw [htvM_c0] at hδ1_dec; rw [hδ1_dec]; ring
      rw [hrew]
      exact orderTop_add_ge
        ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hvP_sub_ge))
        ((WithTop.coe_le_coe.mpr (by omega : sp ≤ (0 + sp) + h)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hvP_sub_ge) hEM_ge))
    have hδ3_rem : ((sp : ℤ) : WithTop ℤ) ≤ (δ3 - HahnSeries.C (cv⁻¹) * EM).orderTop := by
      have htv3_rew : tv3M - HahnSeries.C cv = EM - (tuM - HahnSeries.C au) := by
        linear_combination htv3M_sub_eq
      have htv3_ge : ((h : ℤ) : WithTop ℤ) ≤ (tv3M - HahnSeries.C cv).orderTop := by
        rw [htv3_rew]
        exact orderTop_sub_ge hEM_ge ((WithTop.coe_le_coe.mpr (by omega : h ≤ sp)).trans htuM_sub_ge)
      have hrew : δ3 - HahnSeries.C (cv⁻¹) * EM =
          -(HahnSeries.C (cv⁻¹) * (tuM - HahnSeries.C au)) +
          HahnSeries.C ((v3P.coeff 0)⁻¹) * (v3P - HahnSeries.C (v3P.coeff 0)) +
          HahnSeries.C (κ3 ^ 2) * (v3P - HahnSeries.C (v3P.coeff 0)) * (tv3M - HahnSeries.C cv) := by
        dsimp only [δ3, κ3] at hδ3_dec ⊢
        rw [htv3M_c0] at hδ3_dec; rw [hδ3_dec, htv3_rew]; ring
      rw [hrew]
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
      · rw [orderTop_neg_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) htuM_sub_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hv3P_sub_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : sp ≤ (0 + sp) + h)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hv3P_sub_ge) htv3_ge)
    have hδ1_ge : ((h : ℤ) : WithTop ℤ) ≤ δ1.orderTop := by
      rw [show δ1 = (δ1 - HahnSeries.C (bv⁻¹) * EM) + HahnSeries.C (bv⁻¹) * EM by ring]
      exact orderTop_add_ge ((WithTop.coe_le_coe.mpr (by omega : h ≤ sp)).trans hδ1_rem)
        ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hEM_ge))
    have hδ3_ge : ((h : ℤ) : WithTop ℤ) ≤ δ3.orderTop := by
      rw [show δ3 = (δ3 - HahnSeries.C (cv⁻¹) * EM) + HahnSeries.C (cv⁻¹) * EM by ring]
      exact orderTop_add_ge ((WithTop.coe_le_coe.mpr (by omega : h ≤ sp)).trans hδ3_rem)
        ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hEM_ge))
    have hδ1_ch : δ1.coeff h = bv⁻¹ * γ := by
      rw [show δ1 = (δ1 - HahnSeries.C (bv⁻¹) * EM) + HahnSeries.C (bv⁻¹) * EM by ring,
          HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hh_lt_sp).trans_le hδ1_rem), zero_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hEM_ch]
    have hδ3_ch : δ3.coeff h = cv⁻¹ * γ := by
      rw [show δ3 = (δ3 - HahnSeries.C (cv⁻¹) * EM) + HahnSeries.C (cv⁻¹) * EM by ring,
          HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hh_lt_sp).trans_le hδ3_rem), zero_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hEM_ch]
    -- Leading force identities `κ1^3 * B = κ1 * bv⁻¹` and `κ3^3 * (B - A) = κ3 * cv⁻¹`:
    have hk1B : κ1 ^ 3 * B = κ1 * bv⁻¹ := by
      apply mul_right_cancel₀ hbv_ne
      rw [mul_assoc, hB_bv, mul_assoc, inv_mul_cancel₀ hbv_ne]
      have hi1 : κ1 * κ1⁻¹ = 1 := mul_inv_cancel₀ hκ1_ne
      calc κ1 ^ 3 * (κ1⁻¹) ^ 2 = (κ1 * κ1⁻¹) ^ 2 * κ1 := by ring
        _ = κ1 * 1 := by rw [hi1]; ring
    have hk3BA : κ3 ^ 3 * (B - A) = κ3 * cv⁻¹ := by
      apply mul_right_cancel₀ hcv_ne
      rw [mul_assoc, hBA_cv, mul_assoc, inv_mul_cancel₀ hcv_ne]
      have hi3 : κ3 * κ3⁻¹ = 1 := mul_inv_cancel₀ hκ3_ne
      calc κ3 ^ 3 * (κ3⁻¹) ^ 2 = (κ3 * κ3⁻¹) ^ 2 * κ3 := by ring
        _ = κ3 * 1 := by rw [hi3]; ring
    let C1 : κ := κ1 * bv⁻¹ + κ3 * cv⁻¹
    have hwP_rhs_3sp : (M.Dt (M.Dt wP)).coeff (-3 * sp) = C1 := by
      have hrem : ((-3 * sp + 1 : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 5) ^ 3 * wP + EwP).orderTop :=
        orderTop_add_ge
          (by rw [hneg2]
              exact (WithTop.coe_le_coe.mpr (by dsimp only [sp]; omega :
                  -3 * sp + 1 ≤ (0 + -3 * (M.d 5).order) + 2 * (M.d 5).order)).trans
                (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwP_ge))
          ((WithTop.coe_le_coe.mpr (by omega : -3 * sp + 1 ≤ 0)).trans hEwP)
      have h1c : ((M.r 1) ^ 3 * vP).coeff (-3 * sp) = κ1 ^ 3 * B := by
        have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hvP_nn
        rw [add_zero, hr1_3.2] at hcm; exact hcm
      have h3c : ((M.r 3) ^ 3 * v3P).coeff (-3 * sp) = κ3 ^ 3 * (B - A) := by
        have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hv3P_nn
        have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
        rw [add_zero, hr3_3.2, hv3P_0] at hcm; exact hcm
      have hrew : M.Dt (M.Dt wP) = ((M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P) +
          (-2 * (M.r 5) ^ 3 * wP + EwP) := by
        dsimp only [wP, vP, v3P] at hNP_w ⊢; rw [hNP_w]; ring
      rw [hrew, HahnSeries.coeff_add, HahnSeries.coeff_add, h1c, h3c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero, hk1B, hk3BA]
    -- Now split on `sp = 2 * sq` (Subcase II.3a) vs `sp < 2 * sq` (Subcase II.3b):
    rcases lt_or_eq_of_le hsp_le_2sq with hsp_lt_2sq | hsp_eq_2sq
    · -- Subcase II.3b (`sp < 2 * sq`, `3 * sq < 2 * sp`, so `2 * h < sp` and `C1 = 0`):
      have h2h_lt_sp : 2 * h < sp := by omega
      have hC1_zero : C1 = 0 := by
        rw [← hwP_rhs_3sp]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sp, sq] at hmt_eq_2sp hsp_lt_2sq ⊢; omega :
              -3 * sp < 2 * sq - 2 * M.m_t)).trans_le
            (hnorm.orderTop_Dt_sq_and_coeff hwP_ge).1)
      let C2 : κ := κ1 * (bv⁻¹) ^ 2 + κ3 * (cv⁻¹) ^ 2
      have hC2_ne : C2 ≠ 0 := by
        have hfac : C2 = κ1 * bv⁻¹ * (bv⁻¹ - cv⁻¹) + cv⁻¹ * C1 := by
          dsimp only [C1, C2]; ring
        rw [hfac, hC1_zero, mul_zero, add_zero]
        have hbc_ne : bv⁻¹ - cv⁻¹ ≠ 0 := fun h0 => by
          have hbc : bv = cv := inv_injective (sub_eq_zero.mp h0)
          have hcv_eq : cv = bv - au := by dsimp only [cv, bv, au]; rw [hv3M_eq, HahnSeries.coeff_sub]
          exact hau_ne (by linear_combination hbc + hcv_eq)
        exact mul_ne_zero (mul_ne_zero hκ1_ne (inv_ne_zero hbv_ne)) hbc_ne
      -- Next force term in `Dt^2 wP` at `-3 * sp + h` equals `-(3/2) * γ * C2 ≠ 0`:
      have htay1 := (rel_inv_sqrt_taylor hh_pos hδ1_ge hρ1_1 hrel1).2.2.2
      have htay3 := (rel_inv_sqrt_taylor hh_pos hδ3_ge hρ3_1 hrel3).2.2.2
      have hcube1 : (((h : ℤ) : WithTop ℤ) ≤ ((1 + ρ1) ^ 3 - 1).orderTop) ∧
          ((1 + ρ1) ^ 3 - 1).coeff h = -(3 : κ) * (2 : κ)⁻¹ * (bv⁻¹ * γ) := by
        have hrew : (1 + ρ1) ^ 3 - 1 =
            ((1 + ρ1) ^ 3 - 1 + HahnSeries.C ((3 : κ) * (2 : κ)⁻¹) * δ1) -
            HahnSeries.C ((3 : κ) * (2 : κ)⁻¹) * δ1 := by ring
        refine ⟨?_, ?_⟩
        · rw [hrew]
          exact orderTop_sub_ge ((WithTop.coe_le_coe.mpr (by omega : h ≤ 2 * h)).trans htay1)
            ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) hδ1_ge))
        · rw [hrew, HahnSeries.coeff_sub,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : h < 2 * h)).trans_le htay1), zero_sub,
              HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ1_ch]; ring
      have hcube3 : (((h : ℤ) : WithTop ℤ) ≤ ((1 + ρ3) ^ 3 - 1).orderTop) ∧
          ((1 + ρ3) ^ 3 - 1).coeff h = -(3 : κ) * (2 : κ)⁻¹ * (cv⁻¹ * γ) := by
        have hrew : (1 + ρ3) ^ 3 - 1 =
            ((1 + ρ3) ^ 3 - 1 + HahnSeries.C ((3 : κ) * (2 : κ)⁻¹) * δ3) -
            HahnSeries.C ((3 : κ) * (2 : κ)⁻¹) * δ3 := by ring
        refine ⟨?_, ?_⟩
        · rw [hrew]
          exact orderTop_sub_ge ((WithTop.coe_le_coe.mpr (by omega : h ≤ 2 * h)).trans htay3)
            ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) hδ3_ge))
        · rw [hrew, HahnSeries.coeff_sub,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : h < 2 * h)).trans_le htay3), zero_sub,
              HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ3_ch]; ring
      have hr1_cube_rew : (M.r 1) ^ 3 =
          HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ1 ^ 3) * (1 + ρ1) ^ 3) := by
        have hrw : M.r 1 = HahnSeries.C κ1 * (HahnSeries.single (-sp) 1 * (1 + ρ1)) := hr1_rew
        rw [hrw]
        have hC3 : (HahnSeries.C κ1 : LaurentSeries κ) ^ 3 = HahnSeries.C (κ1 ^ 3) :=
          (map_pow (HahnSeries.C : κ →+* LaurentSeries κ) κ1 3).symm
        have hS3 : (HahnSeries.single (-sp) (1 : κ)) ^ 3 = HahnSeries.single (-3 * sp) 1 := by
          rw [show (HahnSeries.single (-sp) (1 : κ)) ^ 3 =
                HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 by ring,
              HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
              show (-sp + -sp + -sp : ℤ) = -3 * sp by omega]
        calc (HahnSeries.C κ1 * (HahnSeries.single (-sp) 1 * (1 + ρ1))) ^ 3
            = (HahnSeries.single (-sp) 1) ^ 3 * (HahnSeries.C κ1 ^ 3 * (1 + ρ1) ^ 3) := by ring
          _ = HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ1 ^ 3) * (1 + ρ1) ^ 3) := by rw [hS3, hC3]
      have hr3_cube_rew : (M.r 3) ^ 3 =
          HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ3 ^ 3) * (1 + ρ3) ^ 3) := by
        have hrw : M.r 3 = HahnSeries.C κ3 * (HahnSeries.single (-sp) 1 * (1 + ρ3)) := hr3_rew
        rw [hrw]
        have hC3 : (HahnSeries.C κ3 : LaurentSeries κ) ^ 3 = HahnSeries.C (κ3 ^ 3) :=
          (map_pow (HahnSeries.C : κ →+* LaurentSeries κ) κ3 3).symm
        have hS3 : (HahnSeries.single (-sp) (1 : κ)) ^ 3 = HahnSeries.single (-3 * sp) 1 := by
          rw [show (HahnSeries.single (-sp) (1 : κ)) ^ 3 =
                HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 by ring,
              HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
              show (-sp + -sp + -sp : ℤ) = -3 * sp by omega]
        calc (HahnSeries.C κ3 * (HahnSeries.single (-sp) 1 * (1 + ρ3))) ^ 3
            = (HahnSeries.single (-sp) 1) ^ 3 * (HahnSeries.C κ3 ^ 3 * (1 + ρ3) ^ 3) := by ring
          _ = HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ3 ^ 3) * (1 + ρ3) ^ 3) := by rw [hS3, hC3]
      have h13_force : (((-3 * sp + h : ℤ) : WithTop ℤ) ≤
          ((M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P).orderTop) ∧
          ((M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P).coeff (-3 * sp + h) =
            -(3 : κ) * (2 : κ)⁻¹ * γ * C2 := by
        have hv30 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
        have hC_cancel : HahnSeries.C (κ1 ^ 3) * HahnSeries.C B +
            HahnSeries.C (κ3 ^ 3) * HahnSeries.C (v3P.coeff 0) = (0 : LaurentSeries κ) := by
          rw [hv30, ← map_mul, ← map_mul, ← map_add, hk1B, hk3BA]
          change HahnSeries.C C1 = 0
          rw [hC1_zero, map_zero]
        let F_inner : LaurentSeries κ :=
            HahnSeries.C (κ1 ^ 3) * (((1 + ρ1) ^ 3 - 1) * vP) +
            HahnSeries.C (κ3 ^ 3) * (((1 + ρ3) ^ 3 - 1) * v3P) +
            (HahnSeries.C (κ1 ^ 3) * (vP - HahnSeries.C B) +
             HahnSeries.C (κ3 ^ 3) * (v3P - HahnSeries.C (v3P.coeff 0)))
        have hsum_rew : (M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P =
            HahnSeries.single (-3 * sp) 1 * F_inner := by
          dsimp only [F_inner]
          rw [hr1_cube_rew, hr3_cube_rew]
          linear_combination HahnSeries.single (-3 * sp) 1 * hC_cancel
        have hrem_sp : ((sp : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (κ1 ^ 3) * (vP - HahnSeries.C B) +
             HahnSeries.C (κ3 ^ 3) * (v3P - HahnSeries.C (v3P.coeff 0))).orderTop :=
          orderTop_add_ge
            ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) hvP_sub_ge))
            ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) hv3P_sub_ge))
        have ht1_ge : ((h : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (κ1 ^ 3) * (((1 + ρ1) ^ 3 - 1) * vP)).orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + (h + 0))).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hcube1.1 hvP_nn))
        have ht3_ge : ((h : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (κ3 ^ 3) * (((1 + ρ3) ^ 3 - 1) * v3P)).orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + (h + 0))).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hcube3.1 hv3P_nn))
        have hF_ge : ((h : ℤ) : WithTop ℤ) ≤ F_inner.orderTop :=
          orderTop_add_ge (orderTop_add_ge ht1_ge ht3_ge)
            ((WithTop.coe_le_coe.mpr hh_lt_sp.le).trans hrem_sp)
        refine ⟨?_, ?_⟩
        · rw [hsum_rew]
          refine orderTop_mul_ge ?_ hF_ge
          rw [HahnSeries.orderTop_single one_ne_zero]
        · rw [hsum_rew, HahnSeries.coeff_single_mul,
              show (-3 * sp + h - -3 * sp : ℤ) = h by omega, one_mul]
          dsimp only [F_inner]
          rw [HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr hh_lt_sp).trans_le hrem_sp), add_zero,
              HahnSeries.coeff_add,
              HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          have hcm1 := coeff_mul_at_sum_orderTop hcube1.1 hvP_nn
          have hcm3 := coeff_mul_at_sum_orderTop hcube3.1 hv3P_nn
          rw [add_zero, hcube1.2] at hcm1
          rw [add_zero, hcube3.2, hv30] at hcm3
          rw [hcm1, hcm3]
          dsimp only [B, C2] at hk1B hk3BA ⊢
          linear_combination
            (-(3 : κ) * (2 : κ)⁻¹ * bv⁻¹ * γ) * hk1B +
            (-(3 : κ) * (2 : κ)⁻¹ * cv⁻¹ * γ) * hk3BA
      have hrem_w : ((-3 * sp + h + 1 : ℤ) : WithTop ℤ) ≤
          (-2 * (M.r 5) ^ 3 * wP + EwP).orderTop :=
        orderTop_add_ge
          (by rw [hneg2]
              exact (WithTop.coe_le_coe.mpr (by dsimp only [sp, sq, h] at hsq_pos ⊢; omega :
                  -3 * sp + h + 1 ≤ (0 + -3 * (M.d 5).order) + 2 * (M.d 5).order)).trans
                (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwP_ge))
          ((WithTop.coe_le_coe.mpr (by omega : -3 * sp + h + 1 ≤ 0)).trans hEwP)
      have hrew_w : M.Dt (M.Dt wP) = ((M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * v3P) +
          (-2 * (M.r 5) ^ 3 * wP + EwP) := by
        dsimp only [wP, vP, v3P] at hNP_w ⊢; rw [hNP_w]; ring
      have hwP_Dt_ge2 : ((-3 * sp + h : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop := by
        rw [hrew_w]; exact orderTop_add_ge h13_force.1
          ((WithTop.coe_le_coe.mpr (by omega)).trans hrem_w)
      have hwP_Dt_ch : (M.Dt (M.Dt wP)).coeff (-3 * sp + h) =
          -(3 : κ) * (2 : κ)⁻¹ * γ * C2 := by
        rw [hrew_w, HahnSeries.coeff_add, h13_force.2,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem_w), add_zero]
      have hγ_ne : γ ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hγ_bal
        exact mul_ne_zero (pow_ne_zero 3 hκ5_ne) hwM0 hγ_bal.symm
      have hwP_Dt_ch_ne : (M.Dt (M.Dt wP)).coeff (-3 * sp + h) ≠ 0 := by
        rw [hwP_Dt_ch]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hγ_ne) hC2_ne
      have h5sq_eq : 5 * sq = 3 * sp := by
        have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_Dt_ge2, hwP_Dt_ch_ne⟩).2
        rw [hwP_Dt_ord] at ho
        dsimp only [sp, sq, h] at hmt_eq_2sp ho ⊢; omega
      let Λw : κ := ((((2 * sp : ℤ) : κ)⁻¹) ^ 2 * ((2 * sq : ℤ) : κ) * (((2 * sq - 2 * sp : ℤ) : κ)))
      have hdw_bal : Λw * dw = -(3 : κ) * (2 : κ)⁻¹ * γ * C2 := by
        have hc := hnorm.coeff_Dt_sq wP (-3 * sp + h)
        rw [hwP_Dt_ch, hmt_eq_2sp,
            show (-3 * sp + h + 2 * (2 * sp) : ℤ) = 2 * sq by omega,
            show (-3 * sp + h + 2 * sp : ℤ) = 2 * sq - 2 * sp by omega] at hc
        exact hc.symm
      -- Potential `M.hr_sum` at `-sq = -sp + 2 * h`:
      have hidx_pot : -sq = -sp + 2 * h := by omega
      have hlin_δ13 : ((sp : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C κ1 * δ1 + HahnSeries.C κ3 * δ3).orderTop := by
        have hC1_L : HahnSeries.C κ1 * HahnSeries.C (bv⁻¹) +
            HahnSeries.C κ3 * HahnSeries.C (cv⁻¹) = (0 : LaurentSeries κ) := by
          rw [← map_mul, ← map_mul, ← map_add]; change HahnSeries.C C1 = 0; rw [hC1_zero, map_zero]
        have hrew : HahnSeries.C κ1 * δ1 + HahnSeries.C κ3 * δ3 =
            HahnSeries.C κ1 * (δ1 - HahnSeries.C (bv⁻¹) * EM) +
            HahnSeries.C κ3 * (δ3 - HahnSeries.C (cv⁻¹) * EM) := by
          linear_combination EM * hC1_L
        rw [hrew]
        exact orderTop_add_ge
          ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) hδ1_rem))
          ((WithTop.coe_le_coe.mpr (by omega : sp ≤ 0 + sp)).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) hδ3_rem))
      have htay1_3 := (rel_inv_sqrt_taylor hh_pos hδ1_ge hρ1_1 hrel1).2.2.1
      have htay3_3 := (rel_inv_sqrt_taylor hh_pos hδ3_ge hρ3_1 hrel3).2.2.1
      have hδ1_sq_c : (δ1 ^ 2).coeff (2 * h) = (bv⁻¹) ^ 2 * γ ^ 2 := by
        rw [_root_.sq]
        have hc := coeff_mul_at_sum_orderTop hδ1_ge hδ1_ge
        rw [show (h + h : ℤ) = 2 * h by omega, hδ1_ch] at hc; rw [hc]; ring
      have hδ3_sq_c : (δ3 ^ 2).coeff (2 * h) = (cv⁻¹) ^ 2 * γ ^ 2 := by
        rw [_root_.sq]
        have hc := coeff_mul_at_sum_orderTop hδ3_ge hδ3_ge
        rw [show (h + h : ℤ) = 2 * h by omega, hδ3_ch] at hc; rw [hc]; ring
      have hr13_pot : ((M.r 1).coeff (-sq) + (M.r 3).coeff (-sq)) =
          (3 : κ) * (8 : κ)⁻¹ * γ ^ 2 * C2 := by
        rw [hidx_pot, hr1_coeff (2 * h) (by omega), hr3_coeff (2 * h) (by omega)]
        change κ1 * ρ1.coeff (2 * h) + κ3 * ρ3.coeff (2 * h) = _
        let R1 : LaurentSeries κ :=
          ρ1 + HahnSeries.C ((2 : κ)⁻¹) * δ1 - HahnSeries.C ((3 : κ) * (8 : κ)⁻¹) * δ1 ^ 2
        let R3 : LaurentSeries κ :=
          ρ3 + HahnSeries.C ((2 : κ)⁻¹) * δ3 - HahnSeries.C ((3 : κ) * (8 : κ)⁻¹) * δ3 ^ 2
        have hR1_0 : R1.coeff (2 * h) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : 2 * h < 3 * h)).trans_le htay1_3)
        have hR3_0 : R3.coeff (2 * h) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : 2 * h < 3 * h)).trans_le htay3_3)
        have hlin_0 : (HahnSeries.C κ1 * δ1 + HahnSeries.C κ3 * δ3).coeff (2 * h) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr h2h_lt_sp).trans_le hlin_δ13)
        dsimp only [R1] at hR1_0; dsimp only [R3] at hR3_0
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ1_sq_c] at hR1_0
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ3_sq_c] at hR3_0
        rw [HahnSeries.coeff_add,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hlin_0
        dsimp only [C2]
        linear_combination κ1 * hR1_0 + κ3 * hR3_0 - (2 : κ)⁻¹ * hlin_0
      have hr0_pot : (M.r 0).coeff (-sq) = 0 := by
        rw [hidx_pot, hr0_coeff (2 * h) (by omega),
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr h2h_lt_sp).trans_le hρ0_sp), mul_zero]
      have ho0 : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-sq) = 0 := fun e he0 => by
        have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
              (M.order_r_and_coeff e).1, he0, neg_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -sq < 0)).trans_le hge)
      have hsum_sq := congrArg (fun f : LaurentSeries κ => f.coeff (-sq)) M.hr_sum
      have hrhs_sq : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-sq) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      rw [Fin.sum_univ_six] at hsum_sq
      simp only [HahnSeries.coeff_add, hr0_pot, ho0 2 hn2, ho0 4 hn4, hrhs_sq] at hsum_sq
      change 0 + (M.r 1).coeff (-sq) + 0 + (M.r 3).coeff (-sq) + 0 + κ5 = 0 at hsum_sq
      have hpot_eq : κ5 + (3 : κ) * (8 : κ)⁻¹ * γ ^ 2 * C2 = 0 := by
        linear_combination hsum_sq - hr13_pot
      -- Compute `Λw / Λγ = -24 / 11` from `5 * sq = 3 * sp` (`10 * sq = 6 * sp`, `5 * h = sp`):
      have hsp_ne_κ : ((sp : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hΛ_ratio : (11 : κ) * Λw = -(24 : κ) * Λγ := by
        dsimp only [Λw, Λγ]
        have hZ1 : 5 * (2 * sq) = 6 * sp := by omega
        have hZ2 : 5 * (2 * sq - 2 * sp) = -4 * sp := by omega
        have hZ3 : 5 * h = sp := by omega
        have hZ4 : 5 * (2 * sp + h) = 11 * sp := by omega
        apply mul_left_cancel₀ (by norm_num : (25 : κ) ≠ 0)
        have c1 : (5 : κ) * ((2 * sq : ℤ) : κ) = (6 : κ) * ((sp : ℤ) : κ) := by exact_mod_cast hZ1
        have c2 : (5 : κ) * (((2 * sq - 2 * sp : ℤ) : κ)) = -(4 : κ) * ((sp : ℤ) : κ) := by exact_mod_cast hZ2
        have c3 : (5 : κ) * ((h : ℤ) : κ) = ((sp : ℤ) : κ) := by exact_mod_cast hZ3
        have c4 : (5 : κ) * (((2 * sp + h : ℤ) : κ)) = (11 : κ) * ((sp : ℤ) : κ) := by exact_mod_cast hZ4
        calc (25 : κ) * ((11 : κ) *
                ((((2 * sp : ℤ) : κ)⁻¹) ^ 2 * ((2 * sq : ℤ) : κ) * (((2 * sq - 2 * sp : ℤ) : κ))))
            = (11 : κ) * ((((2 * sp : ℤ) : κ)⁻¹) ^ 2) *
                ((5 : κ) * ((2 * sq : ℤ) : κ)) * ((5 : κ) * (((2 * sq - 2 * sp : ℤ) : κ))) := by ring
          _ = (11 : κ) * ((((2 * sp : ℤ) : κ)⁻¹) ^ 2) *
                ((6 : κ) * ((sp : ℤ) : κ)) * (-(4 : κ) * ((sp : ℤ) : κ)) := by rw [c1, c2]
          _ = -(24 : κ) * ((((2 * sp : ℤ) : κ)⁻¹) ^ 2) *
                ((11 : κ) * ((sp : ℤ) : κ)) * ((sp : ℤ) : κ) := by ring
          _ = -(24 : κ) * ((((2 * sp : ℤ) : κ)⁻¹) ^ 2) *
                ((5 : κ) * (((2 * sp + h : ℤ) : κ))) * ((5 : κ) * ((h : ℤ) : κ)) := by rw [← c4, ← c3]
          _ = (25 : κ) * (-(24 : κ) *
                ((((2 * sp : ℤ) : κ)⁻¹) ^ 2 * (((2 * sp + h : ℤ) : κ)) * ((h : ℤ) : κ))) := by ring
      have hdwD1 : κ5 ^ 2 * (dw * D) = 1 := by
        rw [hdw_D, ← mul_pow, mul_inv_cancel₀ hκ5_ne, one_pow]
      have h17_κ5 : (17 : κ) * Λγ * κ5 = 0 := by
        linear_combination
          (11 : κ) * Λγ * hpot_eq -
          (11 : κ) * (4 : κ)⁻¹ * Λγ * γ * hdw_bal +
          (11 : κ) * (4 : κ)⁻¹ * Λw * dw * hγ_bal +
          (4 : κ)⁻¹ * κ5 ^ 3 * dw * D * hΛ_ratio -
          (6 : κ) * Λγ * κ5 * hdwD1
      exact mul_ne_zero (mul_ne_zero (by norm_num) hΛγ_ne) hκ5_ne h17_κ5
    · -- Subcase II.3a (`sp = 2 * sq`, so `h = sq`, `M.m_t = 4 * sq`):
      have hh_sq : h = sq := by omega
      -- From `Dt^2 wP` at `-3 * sp = 2 * sq - 2 * M.m_t`: `-(1/4) * dw = C1`!
      have hsq_ne_κ : ((sq : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hdw_C1 : -(4 : κ)⁻¹ * dw = C1 := by
        have hc := hnorm.coeff_Dt_sq wP (-3 * sp)
        rw [hwP_rhs_3sp, hmt_eq_2sp, hsp_eq_2sq,
            show (-3 * (2 * sq) + 2 * (2 * (2 * sq)) : ℤ) = 2 * sq by omega,
            show (-3 * (2 * sq) + 2 * (2 * sq) : ℤ) = -2 * sq by omega] at hc
        have hlam : ((((2 * (2 * sq) : ℤ) : κ)⁻¹) ^ 2 * ((2 * sq : ℤ) : κ) * (((-2 * sq : ℤ) : κ))) =
            -(4 : κ)⁻¹ := by push_cast; field_simp [hsq_ne_κ]; ring
        rw [hlam] at hc
        exact hc.symm
      have hγ_5_16 : (5 : κ) * (16 : κ)⁻¹ * γ = κ5 ^ 3 * D := by
        have hlam : Λγ = (5 : κ) * (16 : κ)⁻¹ := by
          dsimp only [Λγ]
          rw [hsp_eq_2sq, hh_sq]
          push_cast; field_simp [hsq_ne_κ]; ring
        rwa [hlam] at hγ_bal
      -- Linear Taylor for `ρ1` and `ρ3` at `h = sq`:
      have htay1_2 := (rel_inv_sqrt_taylor hh_pos hδ1_ge hρ1_1 hrel1).2.1
      have htay3_2 := (rel_inv_sqrt_taylor hh_pos hδ3_ge hρ3_1 hrel3).2.1
      have hρ1_ch : ρ1.coeff h = -(2 : κ)⁻¹ * (bv⁻¹ * γ) := by
        have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : h < 2 * h)).trans_le htay1_2)
        rw [HahnSeries.coeff_add] at hc0
        change ρ1.coeff h + (HahnSeries.C ((2 : κ)⁻¹) * δ1).coeff h = 0 at hc0
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ1_ch] at hc0
        linear_combination hc0
      have hρ3_ch : ρ3.coeff h = -(2 : κ)⁻¹ * (cv⁻¹ * γ) := by
        have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : h < 2 * h)).trans_le htay3_2)
        rw [HahnSeries.coeff_add] at hc0
        change ρ3.coeff h + (HahnSeries.C ((2 : κ)⁻¹) * δ3).coeff h = 0 at hc0
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ3_ch] at hc0
        linear_combination hc0
      have hidx_pot : -sq = -sp + h := by omega
      have hr0_pot : (M.r 0).coeff (-sq) = 0 := by
        rw [hidx_pot, hr0_coeff h (by omega),
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hh_lt_sp).trans_le hρ0_sp), mul_zero]
      have hr13_pot : (M.r 1).coeff (-sq) + (M.r 3).coeff (-sq) = -(2 : κ)⁻¹ * γ * C1 := by
        rw [hidx_pot, hr1_coeff h (by omega), hr3_coeff h (by omega)]
        change κ1 * ρ1.coeff h + κ3 * ρ3.coeff h = _
        rw [hρ1_ch, hρ3_ch]; dsimp only [C1]; ring
      have ho0 : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-sq) = 0 := fun e he0 => by
        have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
              (M.order_r_and_coeff e).1, he0, neg_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -sq < 0)).trans_le hge)
      have hsum_sq := congrArg (fun f : LaurentSeries κ => f.coeff (-sq)) M.hr_sum
      have hrhs_sq : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-sq) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      rw [Fin.sum_univ_six] at hsum_sq
      simp only [HahnSeries.coeff_add, hr0_pot, ho0 2 hn2, ho0 4 hn4, hrhs_sq] at hsum_sq
      change 0 + (M.r 1).coeff (-sq) + 0 + (M.r 3).coeff (-sq) + 0 + κ5 = 0 at hsum_sq
      have hpot_eq : κ5 - (2 : κ)⁻¹ * γ * C1 = 0 := by
        linear_combination hsum_sq - hr13_pot
      have hdwD1 : κ5 ^ 2 * (dw * D) = 1 := by
        rw [hdw_D, ← mul_pow, mul_inv_cancel₀ hκ5_ne, one_pow]
      have h7_κ5 : (7 : κ) * κ5 = 0 := by
        linear_combination
          (5 : κ) * hpot_eq -
          (5 : κ) * (2 : κ)⁻¹ * γ * hdw_C1 -
          (2 : κ) * dw * hγ_5_16 -
          (2 : κ) * κ5 * hdwD1
      exact mul_ne_zero (by norm_num) hκ5_ne h7_κ5

end FourZerosPartIILow


/-! ## 5. Part II.E3: Uniform Attached Triangle with `2 * M.m_t ≤ 3 * sp`, `no_four_zeros`, & Master `≥ 3`-Zero Classification (`saari_equal_mass.tex:3869–3976`, `0 sorry`) -/

section FourZerosPartIIHigh

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

set_option maxHeartbeats 1400000 in
/-- Excludes the degree-8 resonant uniform attached triangle (`s0 = s1 = s3 = sp`, `s5 = sq`,
`s2 = s4 = 0`, `sp = 3 * sq`, `2 * M.m_t = 3 * sp`) via the constant chiral pairing
`∑ qM_i * Dt qP_i` (`saari_equal_mass.tex:3899–3976`, `0 sorry`). -/
private lemma no_attached_triangle_uniform_p_eq_4_3 (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hn2 : (M.d 2).order = 0) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (hs10 : (M.d 1).order = (M.d 0).order)
    (hs30 : (M.d 3).order = (M.d 0).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hv3P0 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0)
    (hsp_3sq : (M.d 0).order = 3 * (M.d 5).order)
    (h2mt_3sp : 2 * M.m_t = 3 * (M.d 0).order)
    (hκ_sum : (M.r 0).coeff (-(M.d 0).order) + (M.r 1).coeff (-(M.d 0).order) +
      (M.r 3).coeff (-(M.d 0).order) = 0)
    (hFuP0 : triFu (((M.r 0).coeff (-(M.d 0).order)) ^ 3)
      (((M.r 1).coeff (-(M.d 0).order)) ^ 3) (((M.r 3).coeff (-(M.d 0).order)) ^ 3)
      ((M.qP 1 - M.qP 0).coeff 0) ((M.qP 2 - M.qP 0).coeff 0) = 0)
    (hFvP0 : triFv (((M.r 0).coeff (-(M.d 0).order)) ^ 3)
      (((M.r 1).coeff (-(M.d 0).order)) ^ 3) (((M.r 3).coeff (-(M.d 0).order)) ^ 3)
      ((M.qP 1 - M.qP 0).coeff 0) ((M.qP 2 - M.qP 0).coeff 0) = 0) : False := by
  obtain ⟨EuP, EvP, _, _, E3P, EuM, EvM, _, _, E3M,
    hEuP, hEvP, _, _, hE3P, hEuM, hEvM, _, _, hE3M,
    ⟨hNP_u, hNP_v, _, _, hNP_3⟩, ⟨hNM_u, hNM_v, _, _, hNM_3⟩⟩ := M.att_newton_split_pm hn2 hn4
  let sp := (M.d 0).order; let sq := (M.d 5).order
  let k : ℤ := M.m_t - 4 * sq
  have hsq_2k : sq = 2 * k := by dsimp only [sp, sq, k] at hsp_3sq h2mt_3sp ⊢; omega
  have hk_pos : 1 ≤ k := by dsimp only [sq] at hsq_2k; omega
  have hsp_6k : sp = 6 * k := by dsimp only [sp, sq] at hsp_3sq hsq_2k ⊢; omega
  have hmt_9k : M.m_t = 9 * k := by dsimp only [k] at hsq_2k ⊢; omega
  have hk_ne_κ : ((k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let v3P := M.qP 2 - M.qP 1; let v3M := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  have hv3P_eq : v3P = vP - uP := by dsimp only [v3P, vP, uP]; ring
  have hv3M_eq : v3M = vM - uM := by dsimp only [v3M, vM, uM]; ring
  let A : κ := uP.coeff 0; let B : κ := vP.coeff 0; let D : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hv3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, huP0⟩
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hv3P_ne, hv3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3P_nn, hv3P0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hv3_prod : v3P * v3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hw_prod : wP * wM = M.ZL 5 := (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨huM_ge, _⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 (hZ_ge 0) hu_prod
  obtain ⟨hvM_ge0, _⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hv3M_ge0, _⟩ := orderTop_and_coeff_of_mul_eq hv3P_ne hv3P_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, _⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 5)
    (by rw [mul_comm]; exact hw_prod)
  rw [sub_zero] at huM_ge hvM_ge0 hv3M_ge0 hwP_ge
  have hvM_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rwa [hs10] at hvM_ge0
  have hv3M_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ v3M.orderTop := by rwa [hs30] at hv3M_ge0
  let κ0 : κ := (M.r 0).coeff (-sp)
  let κ1 : κ := (M.r 1).coeff (-sp)
  let κ3 : κ := (M.r 3).coeff (-sp)
  let κ5 : κ := (M.r 5).coeff (-sq)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp only [κ0, sp]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp only [κ1, sp]; rw [← hs10, ← (M.order_r_and_coeff 1).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp only [κ3, sp]; rw [← hs30, ← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ5_ne : κ5 ≠ 0 := by
    dsimp only [κ5, sq]; rw [← (M.order_r_and_coeff 5).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 5)
  let au : κ := uM.coeff (2 * sp)
  let bv : κ := vM.coeff (2 * sp)
  let cv : κ := v3M.coeff (2 * sp)
  let dw : κ := wP.coeff (2 * sq)
  have hcv_eq : cv = bv - au := by dsimp only [cv, bv, au]; rw [hv3M_eq, HahnSeries.coeff_sub]
  have hA_au : A * au = (κ0⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop huP_nn huM_ge
    rw [zero_add, hu_prod, (M.order_ZL_and_coeff 0).2] at hcm; exact hcm.symm
  have hB_bv : B * bv = (κ1⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    have hZ1 := (M.order_ZL_and_coeff 1).2
    rw [hs10] at hZ1
    rw [zero_add, hv_prod] at hcm
    exact hcm.symm.trans hZ1
  have hBA_cv : (B - A) * cv = (κ3⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hv3P_nn hv3M_ge
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    have hZ3 := (M.order_ZL_and_coeff 3).2
    rw [hs30] at hZ3
    rw [zero_add, hv3P_0, hv3_prod] at hcm
    exact hcm.symm.trans hZ3
  have hdw_D : dw * D = (κ5⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hwP_ge hwM_nn
    rw [add_zero, hw_prod, (M.order_ZL_and_coeff 5).2] at hcm; exact hcm.symm
  have hau_ne : au ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hA_au; exact pow_ne_zero 2 (inv_ne_zero hκ0_ne) hA_au.symm
  have hbv_ne : bv ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hB_bv; exact pow_ne_zero 2 (inv_ne_zero hκ1_ne) hB_bv.symm
  have hcv_ne : cv ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hBA_cv; exact pow_ne_zero 2 (inv_ne_zero hκ3_ne) hBA_cv.symm
  obtain ⟨h01_P, h03_P⟩ := (triFu_triFv_eq_zero_iff (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B).mp
    ⟨hFuP0, hFvP0⟩
  let F0 : κ := κ0 ^ 3 * A
  have hF0_ne : F0 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hκ0_ne) huP0
  have hk1B_F0 : κ1 ^ 3 * B = -F0 := by dsimp only [F0]; linear_combination h01_P
  have hk3BA_F0 : κ3 ^ 3 * (B - A) = F0 := h03_P
  have hF0_au : F0 * au = κ0 := by
    dsimp only [F0]
    rw [mul_assoc, hA_au]
    have hi0 : κ0 * κ0⁻¹ = 1 := mul_inv_cancel₀ hκ0_ne
    calc κ0 ^ 3 * (κ0⁻¹) ^ 2 = (κ0 * κ0⁻¹) ^ 2 * κ0 := by ring
      _ = κ0 := by rw [hi0]; ring
  have hF0_bv : F0 * bv = -κ1 := by
    have h1 : (-F0) * bv = κ1 := by
      rw [← hk1B_F0, mul_assoc, hB_bv]
      have hi1 : κ1 * κ1⁻¹ = 1 := mul_inv_cancel₀ hκ1_ne
      calc κ1 ^ 3 * (κ1⁻¹) ^ 2 = (κ1 * κ1⁻¹) ^ 2 * κ1 := by ring
        _ = κ1 := by rw [hi1]; ring
    linear_combination -h1
  have hF0_cv : F0 * cv = κ3 := by
    rw [← hk3BA_F0, mul_assoc, hBA_cv]
    have hi3 : κ3 * κ3⁻¹ = 1 := mul_inv_cancel₀ hκ3_ne
    calc κ3 ^ 3 * (κ3⁻¹) ^ 2 = (κ3 * κ3⁻¹) ^ 2 * κ3 := by ring
      _ = κ3 := by rw [hi3]; ring
  have hr_pow3 := M.r_pow3_orderTop_and_coeff
  have hr0_3 := hr_pow3 0
  have hr1_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
      ((M.r 1) ^ 3).coeff (-3 * sp) = κ1 ^ 3 := by
    have h := hr_pow3 1; rwa [hs10] at h
  have hr3_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
      ((M.r 3) ^ 3).coeff (-3 * sp) = κ3 ^ 3 := by
    have h := hr_pow3 3; rwa [hs30] at h
  have hr5_3 := hr_pow3 5
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- Step 1: Center-of-mass `qM 3` and `qP 3` expansions and `4 * qM 3 * Dt (qP 3)`:
  have h4qP3 : 4 * M.qP 3 = 3 * wP + 2 * vP - uP := four_mul_q3_eq_rel M.qP M.sum_qP_eq_zero
  have h4qM3 : 4 * M.qM 3 = 3 * wM + 2 * vM - uM := four_mul_q3_eq_rel M.qM M.sum_qM_eq_zero
  have h4_C : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) :=
    (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 4).symm
  have h3_C : (3 : LaurentSeries κ) = HahnSeries.C (3 : κ) :=
    (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3).symm
  have h2_C : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
    (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
  have huM_c0 : uM.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * sp)).trans_le huM_ge)
  have hvM_c0 : vM.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * sp)).trans_le hvM_ge)
  have h4qM3_c0 : (4 : κ) * (M.qM 3).coeff 0 = 3 * D := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) h4qM3
    rw [h4_C, h3_C, h2_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_sub, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hvM_c0, huM_c0] at hc
    dsimp only [D]; linear_combination hc
  have hDt_qM3_ge : ((-6 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt (M.qM 3))).orderTop := by
    rw [hNM_3]
    refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -6 * k ≤ 0)).trans hE3M)
    rw [orderTop_neg_mul_eq]
    exact (WithTop.coe_le_coe.mpr (by dsimp only [sq] at hsq_2k; omega :
        -6 * k ≤ -3 * (M.d 5).order + 0)).trans
      (orderTop_mul_ge hr5_3.1 hwM_nn)
  have hqM3_sub_ge : ((9 * k : ℤ) : WithTop ℤ) ≤
      (4 * M.qM 3 - HahnSeries.C (3 * D)).orderTop := by
    have hm := hnorm.orderTop_sub_C_of_Dt_sq_ge (M.qM_orderTop_nonneg 3) hDt_qM3_ge
    rw [show min M.m_t (-6 * k + 2 * M.m_t) = 9 * k by omega] at hm
    have hrew : 4 * M.qM 3 - HahnSeries.C (3 * D) =
        HahnSeries.C (4 : κ) * (M.qM 3 - HahnSeries.C ((M.qM 3).coeff 0)) := by
      rw [← h4qM3_c0, map_mul, h4_C]; ring
    rw [hrew, show (9 * k : ℤ) = 0 + 9 * k by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _) hm
  have hDt_qP3 : (((-2 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt (M.qP 3))).orderTop) ∧
      (M.Dt (M.Dt (M.qP 3))).coeff (-2 * k) = -κ5 ^ 3 * dw := by
    have hdom_ge : ((-2 * k : ℤ) : WithTop ℤ) ≤ (-(M.r 5) ^ 3 * wP).orderTop := by
      rw [orderTop_neg_mul_eq]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [sq] at hsq_2k; omega :
          -2 * k ≤ -3 * (M.d 5).order + 2 * (M.d 5).order)).trans
        (orderTop_mul_ge hr5_3.1 hwP_ge)
    have hdom_c : (-(M.r 5) ^ 3 * wP).coeff (-2 * k) = -κ5 ^ 3 * dw := by
      rw [show (-2 * k : ℤ) = -3 * (M.d 5).order + 2 * (M.d 5).order by
            dsimp only [sq] at hsq_2k; omega,
          coeff_neg_mul, coeff_mul_at_sum_orderTop hr5_3.1 hwP_ge, hr5_3.2]
      dsimp only [κ5, dw, sq]; ring
    refine ⟨?_, ?_⟩
    · rw [hNP_3]; exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega : -2 * k ≤ 0)).trans hE3P)
    · rw [hNP_3, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -2 * k < 0)).trans_le hE3P), add_zero]
  have hqP3_van : ∀ j : ℤ, j < 16 * k → j ≠ 0 → j ≠ 9 * k → (M.qP 3).coeff j = 0 := by
    intro j hj hj0 hj9
    exact hnorm.coeff_eq_zero_of_lt_Dt_sq_orderTop hDt_qP3.1
      (by omega : j < -2 * k + 2 * M.m_t) hj0 (by omega)
  have hDt_qP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.qP 3)).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro m hm
    rw [hnorm.coeff_Dt]
    by_cases hm_lt : m < -9 * k
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : m + M.m_t < 0)).trans_le
              (M.qP_orderTop_nonneg 3)),
          mul_zero]
    · by_cases hm_eq : m = -9 * k
      · rw [show m + M.m_t = 0 by omega, Int.cast_zero, mul_zero, zero_mul]
      · rw [hqP3_van (m + M.m_t) (by omega) (by omega) (by omega), mul_zero]
  have hDt_qP3_van : ∀ m : ℤ, 0 < m → m < 7 * k → (M.Dt (M.qP 3)).coeff m = 0 := by
    intro m hm0 hm7
    rw [hnorm.coeff_Dt, hqP3_van (m + M.m_t) (by omega) (by omega) (by omega), mul_zero]
  have hDt_qP3_7k : (M.Dt (M.qP 3)).coeff (7 * k) = -(9 : κ) * (7 : κ)⁻¹ * κ5 ^ 3 * dw := by
    have hc2 := hnorm.coeff_Dt_sq (M.qP 3) (-2 * k)
    rw [hDt_qP3.2, hmt_9k,
        show (-2 * k + 2 * (9 * k) : ℤ) = 16 * k by omega,
        show (-2 * k + 9 * k : ℤ) = 7 * k by omega] at hc2
    have hc1 := hnorm.coeff_Dt (M.qP 3) (7 * k)
    rw [hmt_9k, show (7 * k + 9 * k : ℤ) = 16 * k by omega] at hc1
    have hlam2 : ((((9 * k : ℤ) : κ)⁻¹) ^ 2 * ((16 * k : ℤ) : κ) * ((7 * k : ℤ) : κ)) =
        (112 : κ) * (81 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]; ring
    have hlam1 : ((((9 * k : ℤ) : κ)⁻¹) * ((16 * k : ℤ) : κ)) =
        (16 : κ) * (9 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]
    rw [hlam2] at hc2; rw [hlam1] at hc1
    linear_combination hc1 - (9 : κ) * (7 : κ)⁻¹ * hc2
  have h4qM3_Dt_van : ∀ m : ℤ, 0 < m → m < 7 * k →
      (4 * M.qM 3 * M.Dt (M.qP 3)).coeff m = 0 := by
    intro m hm0 hm7
    have hrem_ge : ((9 * k : ℤ) : WithTop ℤ) ≤
        ((4 * M.qM 3 - HahnSeries.C (3 * D)) * M.Dt (M.qP 3)).orderTop := by
      rw [show (9 * k : ℤ) = 9 * k + 0 by omega]
      exact orderTop_mul_ge hqM3_sub_ge hDt_qP3_nn
    rw [show 4 * M.qM 3 * M.Dt (M.qP 3) =
          HahnSeries.C (3 * D) * M.Dt (M.qP 3) +
          (4 * M.qM 3 - HahnSeries.C (3 * D)) * M.Dt (M.qP 3) by ring,
        HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : m < 9 * k)).trans_le hrem_ge), add_zero,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hDt_qP3_van m hm0 hm7, mul_zero]
  have h4qM3_Dt_7k : (4 * M.qM 3 * M.Dt (M.qP 3)).coeff (7 * k) =
      -(27 : κ) * (7 : κ)⁻¹ * κ5 := by
    have hrem_ge : ((9 * k : ℤ) : WithTop ℤ) ≤
        ((4 * M.qM 3 - HahnSeries.C (3 * D)) * M.Dt (M.qP 3)).orderTop := by
      rw [show (9 * k : ℤ) = 9 * k + 0 by omega]
      exact orderTop_mul_ge hqM3_sub_ge hDt_qP3_nn
    rw [show 4 * M.qM 3 * M.Dt (M.qP 3) =
          HahnSeries.C (3 * D) * M.Dt (M.qP 3) +
          (4 * M.qM 3 - HahnSeries.C (3 * D)) * M.Dt (M.qP 3) by ring,
        HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : 7 * k < 9 * k)).trans_le hrem_ge), add_zero,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hDt_qP3_7k]
    have hi5 : κ5 * κ5⁻¹ = 1 := mul_inv_cancel₀ hκ5_ne
    calc 3 * D * (-(9 : κ) * (7 : κ)⁻¹ * κ5 ^ 3 * dw)
        = -(27 : κ) * (7 : κ)⁻¹ * κ5 ^ 3 * (dw * D) := by ring
      _ = -(27 : κ) * (7 : κ)⁻¹ * (κ5 * κ5⁻¹) ^ 2 * κ5 := by rw [hdw_D]; ring
      _ = -(27 : κ) * (7 : κ)⁻¹ * κ5 := by rw [hi5]; ring
  -- Step 2: Constant chiral pairing `4 * qM 3 * Dt (qP 3) + triIP uM vM (Dt uP) (Dt vP) = C (3 * cL)`:
  obtain ⟨cL, hcL⟩ := M.sum_qM_mul_Dt_qP_eq_C
  have hsum_Dt_qP : (∑ i : Fin 4, M.Dt (M.qP i)) = 0 := by
    have hs := congrArg M.Dt M.sum_qP_eq_zero
    rw [← map_zero (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C,
        Fin.sum_univ_four, M.Dt_add, M.Dt_add, M.Dt_add] at hs
    rw [Fin.sum_univ_four]; exact hs
  have hpair_C : 4 * M.qM 3 * M.Dt (M.qP 3) + triIP uM vM (M.Dt uP) (M.Dt vP) =
      HahnSeries.C (3 * cL) := by
    have hdec := three_mul_sum_center_decomp M.qM (fun i => M.Dt (M.qP i))
      M.sum_qM_eq_zero hsum_Dt_qP
    rw [hcL, ← M.Dt_sub (M.qP 1) (M.qP 0), ← M.Dt_sub (M.qP 2) (M.qP 0),
        h3_C, ← map_mul] at hdec
    exact hdec.symm
  -- Helper evaluating `(triIP uM vM (Dt uP) (Dt vP)).coeff (3 * k + h)` when `uP, vP` vanish on `[1, h)`:
  have htriIP_coeff : ∀ h : ℤ, 1 ≤ h → h ≤ 4 * k →
      (∀ j : ℤ, 1 ≤ j → j < h → uP.coeff j = 0 ∧ vP.coeff j = 0) →
      (triIP uM vM (M.Dt uP) (M.Dt vP)).coeff (3 * k + h) =
        ((((9 * k : ℤ) : κ)⁻¹) * ((h : ℤ) : κ)) * triIP au bv (uP.coeff h) (vP.coeff h) := by
    intro h hh1 hh4 hvan
    have hDt_ge : ∀ (f : LaurentSeries κ), ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop →
        (∀ j : ℤ, 1 ≤ j → j < h → f.coeff j = 0) →
        (((-9 * k + h : ℤ) : WithTop ℤ) ≤ (M.Dt f).orderTop) ∧
        (M.Dt f).coeff (-9 * k + h) = ((((9 * k : ℤ) : κ)⁻¹) * ((h : ℤ) : κ)) * f.coeff h := by
      intro f hf_nn hf_van
      refine ⟨?_, ?_⟩
      · rw [le_orderTop_iff_coeff_eq_zero]
        intro n hn
        rw [hnorm.coeff_Dt]
        by_cases hn_lt : n < -9 * k
        · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : n + M.m_t < 0)).trans_le hf_nn),
              mul_zero]
        · by_cases hn_eq : n = -9 * k
          · rw [show n + M.m_t = 0 by omega, Int.cast_zero, mul_zero, zero_mul]
          · rw [hf_van (n + M.m_t) (by omega) (by omega), mul_zero]
      · rw [hnorm.coeff_Dt, hmt_9k, show (-9 * k + h + 9 * k : ℤ) = h by omega]
    obtain ⟨hDtu_ge, hDtu_c⟩ := hDt_ge uP huP_nn (fun j hj1 hjh => (hvan j hj1 hjh).1)
    obtain ⟨hDtv_ge, hDtv_c⟩ := hDt_ge vP hvP_nn (fun j hj1 hjh => (hvan j hj1 hjh).2)
    have hDtv3_ge : ((-9 * k + h : ℤ) : WithTop ℤ) ≤ (M.Dt vP - M.Dt uP).orderTop :=
      orderTop_sub_ge hDtv_ge hDtu_ge
    have huM_12 : ((12 * k : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
      dsimp only [sp] at huM_ge hsp_6k; rwa [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring] at huM_ge
    have hvM_12 : ((12 * k : ℤ) : WithTop ℤ) ≤ vM.orderTop := by
      dsimp only [sp] at hvM_ge hsp_6k; rwa [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring] at hvM_ge
    have hv3M_12 : ((12 * k : ℤ) : WithTop ℤ) ≤ (vM - uM).orderTop := by
      rw [← hv3M_eq]
      dsimp only [sp] at hv3M_ge hsp_6k; rwa [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring] at hv3M_ge
    have hcm1 := coeff_mul_at_sum_orderTop huM_12 hDtu_ge
    have hcm2 := coeff_mul_at_sum_orderTop hvM_12 hDtv_ge
    have hcm3 := coeff_mul_at_sum_orderTop hv3M_12 hDtv3_ge
    rw [show (12 * k + (-9 * k + h) : ℤ) = 3 * k + h by omega] at hcm1 hcm2 hcm3
    have hau12 : uM.coeff (12 * k) = au := by
      dsimp only [au, sp] at hsp_6k ⊢; rw [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring]
    have hbv12 : vM.coeff (12 * k) = bv := by
      dsimp only [bv, sp] at hsp_6k ⊢; rw [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring]
    have hcv12 : (vM - uM).coeff (12 * k) = bv - au := by
      rw [HahnSeries.coeff_sub, hbv12, hau12]
    dsimp only [triIP]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hcm1, hcm2, hcm3,
        hau12, hbv12, hcv12, HahnSeries.coeff_sub, hDtu_c, hDtv_c]
    ring
  -- Strong induction on `n : ℕ` proving `uP.coeff j = 0 ∧ vP.coeff j = 0` for `1 ≤ j < 4 * k`:
  have hP_van_nat : ∀ n : ℕ, 1 ≤ (n : ℤ) → (n : ℤ) < 4 * k →
      uP.coeff (n : ℤ) = 0 ∧ vP.coeff (n : ℤ) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1 hn4
      have hvan_lt : ∀ j : ℤ, 1 ≤ j → j < (n : ℤ) → uP.coeff j = 0 ∧ vP.coeff j = 0 := by
        intro j hj1 hjn
        have hj_eq : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
        rw [← hj_eq]
        exact ih j.toNat (by omega) (by omega) (by omega)
      -- `4 * qP 3 = 3 * wP + 2 * vP - uP` at `n` gives `uP.coeff n = 2 * vP.coeff n`:
      have hu2v : uP.coeff (n : ℤ) = 2 * vP.coeff (n : ℤ) := by
        have hc := congrArg (fun f : LaurentSeries κ => f.coeff (n : ℤ)) h4qP3
        have hw_n : wP.coeff (n : ℤ) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sq] at hsq_2k; omega :
              (n : ℤ) < 2 * (M.d 5).order)).trans_le hwP_ge)
        rw [h4_C, h3_C, h2_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            hqP3_van (n : ℤ) (by omega) (by omega) (by omega), mul_zero,
            HahnSeries.coeff_sub, HahnSeries.coeff_add,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hw_n, mul_zero, zero_add,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
        linear_combination hc
      have hpair_n := congrArg (fun f : LaurentSeries κ => f.coeff (3 * k + (n : ℤ))) hpair_C
      rw [HahnSeries.coeff_add, h4qM3_Dt_van (3 * k + (n : ℤ)) (by omega) (by omega), zero_add,
          htriIP_coeff (n : ℤ) hn1 hn4.le hvan_lt, hu2v,
          HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at hpair_n
      have htri_2 : triIP au bv (2 * vP.coeff (n : ℤ)) (vP.coeff (n : ℤ)) =
          3 * au * vP.coeff (n : ℤ) := by dsimp only [triIP]; ring
      rw [htri_2] at hpair_n
      have hfac_ne : ((((9 * k : ℤ) : κ)⁻¹) * (((n : ℤ) : κ))) * (3 * au) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr (by omega)))
            (Int.cast_ne_zero.mpr (by omega)))
          (mul_ne_zero (by norm_num) hau_ne)
      have hv0 : vP.coeff (n : ℤ) = 0 :=
        (mul_eq_zero.mp (show ((((9 * k : ℤ) : κ)⁻¹) * (((n : ℤ) : κ))) * (3 * au) *
          vP.coeff (n : ℤ) = 0 by linear_combination hpair_n)).resolve_left hfac_ne
      exact ⟨by rw [hu2v, hv0, mul_zero], hv0⟩
  have hP_van : ∀ j : ℤ, 1 ≤ j → j < 4 * k → uP.coeff j = 0 ∧ vP.coeff j = 0 := by
    intro j hj1 hj4
    have hj_eq : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [← hj_eq]
    exact hP_van_nat j.toNat (by omega) (by omega)
  have huP_sub_ge : ((4 * k : ℤ) : WithTop ℤ) ≤ (uP - HahnSeries.C A).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hj_neg : j < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le huP_nn),
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    · by_cases hj0 : j = 0
      · subst hj0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [(hP_van j (by omega) hj).1, HahnSeries.coeff_single_of_ne hj0, sub_zero]
  have hvP_sub_ge : ((4 * k : ℤ) : WithTop ℤ) ≤ (vP - HahnSeries.C B).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hj_neg : j < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le hvP_nn),
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    · by_cases hj0 : j = 0
      · subst hj0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [(hP_van j (by omega) hj).2, HahnSeries.coeff_single_of_ne hj0, sub_zero]
  have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
  have hv3P_sub_ge : ((4 * k : ℤ) : WithTop ℤ) ≤ (v3P - HahnSeries.C (B - A)).orderTop := by
    rw [hv3P_eq, map_sub,
        show vP - uP - (HahnSeries.C B - HahnSeries.C A) =
          (vP - HahnSeries.C B) - (uP - HahnSeries.C A) by ring]
    exact orderTop_sub_ge hvP_sub_ge huP_sub_ge
  let ξu : κ := uP.coeff (4 * k)
  let ξv : κ := vP.coeff (4 * k)
  have h2ξv_ξu : 2 * ξv - ξu = -3 * dw := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (4 * k)) h4qP3
    have hw_4k : wP.coeff (4 * k) = dw := by
      dsimp only [dw, sq] at hsq_2k ⊢; rw [hsq_2k, show (2 * (2 * k) : ℤ) = 4 * k by ring]
    rw [h4_C, h3_C, h2_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hqP3_van (4 * k) (by omega) (by omega) (by omega), mul_zero,
        HahnSeries.coeff_sub, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hw_4k,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
    dsimp only [ξu, ξv]; linear_combination -hc
  have htriIP_243_28 : triIP au bv ξu ξv = (243 : κ) * (28 : κ)⁻¹ * κ5 := by
    have hpair_7k := congrArg (fun f : LaurentSeries κ => f.coeff (7 * k)) hpair_C
    rw [show (7 * k : ℤ) = 3 * k + 4 * k by omega, HahnSeries.coeff_add,
        htriIP_coeff (4 * k) (by omega) le_rfl hP_van,
        show (3 * k + 4 * k : ℤ) = 7 * k by omega, h4qM3_Dt_7k,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at hpair_7k
    have hlam : ((((9 * k : ℤ) : κ)⁻¹) * ((4 * k : ℤ) : κ)) = (4 : κ) * (9 : κ)⁻¹ := by
      push_cast; field_simp [hk_ne_κ]
    rw [hlam] at hpair_7k
    dsimp only [ξu, ξv]; linear_combination (9 : κ) * (4 : κ)⁻¹ * hpair_7k
  -- Step 3: Relative series `(δe, ρe)` on `{0, 1, 3}` and `4 * k ≤ Δv.orderTop`:
  let tuM : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * uM
  let tvM : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * vM
  let tv3M : LaurentSeries κ := HahnSeries.single (-2 * sp) 1 * v3M
  have htuM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
      (orderTop_mul_ge ?_ huM_ge); rw [HahnSeries.orderTop_single one_ne_zero]
  have htvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tvM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
      (orderTop_mul_ge ?_ hvM_ge); rw [HahnSeries.orderTop_single one_ne_zero]
  have htv3M_nn : ((0 : ℤ) : WithTop ℤ) ≤ tv3M.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * sp + 2 * sp)).trans
      (orderTop_mul_ge ?_ hv3M_ge); rw [HahnSeries.orderTop_single one_ne_zero]
  have htuM_c0 : tuM.coeff 0 = au := by
    dsimp only [tuM, au]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
  have htvM_c0 : tvM.coeff 0 = bv := by
    dsimp only [tvM, bv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
  have htv3M_c0 : tv3M.coeff 0 = cv := by
    dsimp only [tv3M, cv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * sp : ℤ) = 2 * sp by omega]
  have htuM_sub_1 : ((1 : ℤ) : WithTop ℤ) ≤ (tuM - HahnSeries.C au).orderTop :=
    succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge htuM_nn (orderTop_C_nonneg _))
      (by rw [HahnSeries.coeff_sub, htuM_c0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self])
  have htvM_sub_1 : ((1 : ℤ) : WithTop ℤ) ≤ (tvM - HahnSeries.C bv).orderTop :=
    succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge htvM_nn (orderTop_C_nonneg _))
      (by rw [HahnSeries.coeff_sub, htvM_c0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self])
  have htv3M_sub_1 : ((1 : ℤ) : WithTop ℤ) ≤ (tv3M - HahnSeries.C cv).orderTop :=
    succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge htv3M_nn (orderTop_C_nonneg _))
      (by rw [HahnSeries.coeff_sub, htv3M_c0, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self])
  have hS_sp : ∀ e0 e1 : LaurentSeries κ,
      e0 * e1 = HahnSeries.single (2 * sp) 1 * (e0 * (HahnSeries.single (-2 * sp) 1 * e1)) := by
    intro e0 e1
    calc e0 * e1 = (HahnSeries.single (2 * sp) 1 * HahnSeries.single (-2 * sp) 1) * (e0 * e1) := by
          rw [HahnSeries.single_mul_single, mul_one,
              show (2 * sp + -2 * sp : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
      _ = HahnSeries.single (2 * sp) 1 * (e0 * (HahnSeries.single (-2 * sp) 1 * e1)) := by ring
  obtain ⟨_, _, _, _, hρ0_1, hrel0, hδ0_dec, hr0_rew, hr0_coeff⟩ :=
    M.nontrue_edge_rel_series 0 sp uP tuM rfl huP_nn htuM_nn huP0
      (hu_prod.symm.trans (hS_sp uP uM))
  obtain ⟨_, _, _, _, hρ1_1, hrel1, hδ1_dec, hr1_rew, hr1_coeff⟩ :=
    M.nontrue_edge_rel_series 1 sp vP tvM hs10 hvP_nn htvM_nn hvP0
      (hv_prod.symm.trans (hS_sp vP vM))
  obtain ⟨_, _, _, _, hρ3_1, hrel3, hδ3_dec, hr3_rew, hr3_coeff⟩ :=
    M.nontrue_edge_rel_series 3 sp v3P tv3M hs30 hv3P_nn htv3M_nn hv3P0
      (hv3_prod.symm.trans (hS_sp v3P v3M))
  let δ0 : LaurentSeries κ := HahnSeries.C (κ0 ^ 2) * (uP * tuM) - 1
  let ρ0 : LaurentSeries κ := HahnSeries.C (κ0⁻¹) * HahnSeries.single sp 1 * M.r 0 - 1
  let δ1 : LaurentSeries κ := HahnSeries.C (κ1 ^ 2) * (vP * tvM) - 1
  let ρ1 : LaurentSeries κ := HahnSeries.C (κ1⁻¹) * HahnSeries.single sp 1 * M.r 1 - 1
  let δ3 : LaurentSeries κ := HahnSeries.C (κ3 ^ 2) * (v3P * tv3M) - 1
  let ρ3 : LaurentSeries κ := HahnSeries.C (κ3⁻¹) * HahnSeries.single sp 1 * M.r 3 - 1
  let gu : LaurentSeries κ := HahnSeries.C (au⁻¹) * (tuM - HahnSeries.C au)
  let Δv : LaurentSeries κ := (tvM - HahnSeries.C bv) - HahnSeries.C bv * gu
  have hΔv_1 : ((1 : ℤ) : WithTop ℤ) ≤ Δv.orderTop :=
    orderTop_sub_ge htvM_sub_1
      ((WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ 0 + (0 + 1))).trans
        (orderTop_mul_ge (orderTop_C_nonneg _)
          (orderTop_mul_ge (orderTop_C_nonneg _) htuM_sub_1)))
  have hR10_ge : ((4 * k : ℤ) : WithTop ℤ) ≤
      ((δ1 - δ0) - HahnSeries.C (bv⁻¹) * Δv).orderTop := by
    have hbv_id : HahnSeries.C (bv⁻¹) * HahnSeries.C bv = (1 : LaurentSeries κ) := by
      rw [← map_mul, inv_mul_cancel₀ hbv_ne, map_one]
    have hrew : (δ1 - δ0) - HahnSeries.C (bv⁻¹) * Δv =
        (HahnSeries.C (B⁻¹) * (vP - HahnSeries.C B) - HahnSeries.C (A⁻¹) * (uP - HahnSeries.C A)) +
        (HahnSeries.C (κ1 ^ 2) * (vP - HahnSeries.C B) * (tvM - HahnSeries.C bv) -
         HahnSeries.C (κ0 ^ 2) * (uP - HahnSeries.C A) * (tuM - HahnSeries.C au)) := by
      dsimp only [δ1, δ0, κ1, κ0, B, A, Δv, gu] at hδ1_dec hδ0_dec ⊢
      rw [htvM_c0] at hδ1_dec; rw [htuM_c0] at hδ0_dec
      rw [hδ1_dec, hδ0_dec]
      linear_combination (HahnSeries.C (au⁻¹) * (tuM - HahnSeries.C au)) * hbv_id
    rw [hrew]
    refine orderTop_add_ge (orderTop_sub_ge ?_ ?_) (orderTop_sub_ge ?_ ?_)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) hvP_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ (0 + 4 * k) + 1)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hvP_sub_ge) htvM_sub_1)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ (0 + 4 * k) + 1)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge) htuM_sub_1)
  have hR30_ge : ((4 * k : ℤ) : WithTop ℤ) ≤
      ((δ3 - δ0) - HahnSeries.C (cv⁻¹) * Δv).orderTop := by
    have hcv_id : HahnSeries.C (cv⁻¹) * HahnSeries.C cv = (1 : LaurentSeries κ) := by
      rw [← map_mul, inv_mul_cancel₀ hcv_ne, map_one]
    have hau_id : HahnSeries.C au * HahnSeries.C (au⁻¹) = (1 : LaurentSeries κ) := by
      rw [← map_mul, mul_inv_cancel₀ hau_ne, map_one]
    have htv3_Δ : tv3M - HahnSeries.C cv = HahnSeries.C cv * gu + Δv := by
      dsimp only [tv3M, tvM, tuM, Δv, gu]
      rw [hv3M_eq, hcv_eq, map_sub]
      linear_combination (HahnSeries.single (-2 * sp) 1 * uM - HahnSeries.C au) * hau_id
    have hrew : (δ3 - δ0) - HahnSeries.C (cv⁻¹) * Δv =
        (HahnSeries.C ((B - A)⁻¹) * (v3P - HahnSeries.C (B - A)) -
          HahnSeries.C (A⁻¹) * (uP - HahnSeries.C A)) +
        (HahnSeries.C (κ3 ^ 2) * (v3P - HahnSeries.C (B - A)) * (tv3M - HahnSeries.C cv) -
          HahnSeries.C (κ0 ^ 2) * (uP - HahnSeries.C A) * (tuM - HahnSeries.C au)) := by
      dsimp only [δ3, δ0, κ3, κ0, A] at hδ3_dec hδ0_dec ⊢
      rw [htv3M_c0, hv3P_0] at hδ3_dec; rw [htuM_c0] at hδ0_dec
      rw [hδ3_dec, hδ0_dec, htv3_Δ]
      linear_combination gu * hcv_id
    rw [hrew]
    refine orderTop_add_ge (orderTop_sub_ge ?_ ?_) (orderTop_sub_ge ?_ ?_)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) hv3P_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ (0 + 4 * k) + 1)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hv3P_sub_ge) htv3M_sub_1)
    · exact (WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ (0 + 4 * k) + 1)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) huP_sub_ge) htuM_sub_1)
  -- Decomposition of `(M.r e)^3` and leading constant-position force differences:
  have hr_cube_rew : ∀ (e : Fin 6) (κ_e : κ) (ρ_e : LaurentSeries κ),
      M.r e = HahnSeries.C κ_e * (HahnSeries.single (-sp) 1 * (1 + ρ_e)) →
      (M.r e) ^ 3 = HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ_e ^ 3) * (1 + ρ_e) ^ 3) := by
    intro e κ_e ρ_e hrw
    rw [hrw]
    have hC3 : (HahnSeries.C κ_e : LaurentSeries κ) ^ 3 = HahnSeries.C (κ_e ^ 3) :=
      (map_pow (HahnSeries.C : κ →+* LaurentSeries κ) κ_e 3).symm
    have hS3 : (HahnSeries.single (-sp) (1 : κ)) ^ 3 = HahnSeries.single (-3 * sp) 1 := by
      rw [show (HahnSeries.single (-sp) (1 : κ)) ^ 3 =
            HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 * HahnSeries.single (-sp) 1 by ring,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
          show (-sp + -sp + -sp : ℤ) = -3 * sp by omega]
    calc (HahnSeries.C κ_e * (HahnSeries.single (-sp) 1 * (1 + ρ_e))) ^ 3
        = (HahnSeries.single (-sp) 1) ^ 3 * (HahnSeries.C κ_e ^ 3 * (1 + ρ_e) ^ 3) := by ring
      _ = HahnSeries.single (-3 * sp) 1 * (HahnSeries.C (κ_e ^ 3) * (1 + ρ_e) ^ 3) := by rw [hS3, hC3]
  have hr0_c3 := hr_cube_rew 0 κ0 ρ0 hr0_rew
  have hr1_c3 := hr_cube_rew 1 κ1 ρ1 hr1_rew
  have hr3_c3 := hr_cube_rew 3 κ3 ρ3 hr3_rew
  have hCF_0 : (HahnSeries.C (κ0 ^ 3) : LaurentSeries κ) * HahnSeries.C A = HahnSeries.C F0 :=
    (map_mul (HahnSeries.C : κ →+* LaurentSeries κ) (κ0 ^ 3) A).symm
  have hCF_1 : (HahnSeries.C (κ1 ^ 3) : LaurentSeries κ) * HahnSeries.C B = -HahnSeries.C F0 := by
    rw [← map_mul, hk1B_F0, map_neg]
  have hCF_3 : (HahnSeries.C (κ3 ^ 3) : LaurentSeries κ) * HahnSeries.C (B - A) = HahnSeries.C F0 := by
    rw [← map_mul, hk3BA_F0]
  let RuP : LaurentSeries κ :=
    -2 * (M.r 0) ^ 3 * (uP - HahnSeries.C A) -
    (M.r 1) ^ 3 * (vP - HahnSeries.C B) +
    (M.r 3) ^ 3 * (v3P - HahnSeries.C (B - A))
  let RvP : LaurentSeries κ :=
    -(M.r 0) ^ 3 * (uP - HahnSeries.C A) -
    2 * (M.r 1) ^ 3 * (vP - HahnSeries.C B) -
    (M.r 3) ^ 3 * (v3P - HahnSeries.C (B - A))
  have hNP_u_dec : M.Dt (M.Dt uP) =
      HahnSeries.single (-3 * sp) 1 *
        (HahnSeries.C F0 * (((1 + ρ1) ^ 3 - (1 + ρ0) ^ 3) + ((1 + ρ3) ^ 3 - (1 + ρ0) ^ 3))) +
      RuP + EuP := by
    dsimp only [uP, vP, v3P] at hNP_u RuP ⊢
    rw [hNP_u]
    have hC_part :
        -2 * (M.r 0) ^ 3 * HahnSeries.C A - (M.r 1) ^ 3 * HahnSeries.C B +
          (M.r 3) ^ 3 * HahnSeries.C (B - A) =
        HahnSeries.single (-3 * sp) 1 *
          (HahnSeries.C F0 * (((1 + ρ1) ^ 3 - (1 + ρ0) ^ 3) + ((1 + ρ3) ^ 3 - (1 + ρ0) ^ 3))) := by
      rw [hr0_c3, hr1_c3, hr3_c3, hneg2]
      have hneg2' : HahnSeries.C (-2 : κ) = -(2 : LaurentSeries κ) := hneg2.symm
      rw [hneg2']
      linear_combination
        -2 * HahnSeries.single (-3 * sp) 1 * (1 + ρ0) ^ 3 * hCF_0 -
        HahnSeries.single (-3 * sp) 1 * (1 + ρ1) ^ 3 * hCF_1 +
        HahnSeries.single (-3 * sp) 1 * (1 + ρ3) ^ 3 * hCF_3
    linear_combination hC_part
  have hNP_v_dec : M.Dt (M.Dt vP) =
      HahnSeries.single (-3 * sp) 1 *
        (HahnSeries.C F0 * (2 * ((1 + ρ1) ^ 3 - (1 + ρ0) ^ 3) - ((1 + ρ3) ^ 3 - (1 + ρ0) ^ 3))) +
      RvP + ((M.r 5) ^ 3 * wP + EvP) := by
    dsimp only [uP, vP, v3P, wP] at hNP_v RvP ⊢
    rw [hNP_v]
    have hC_part :
        -(M.r 0) ^ 3 * HahnSeries.C A - 2 * (M.r 1) ^ 3 * HahnSeries.C B -
          (M.r 3) ^ 3 * HahnSeries.C (B - A) =
        HahnSeries.single (-3 * sp) 1 *
          (HahnSeries.C F0 * (2 * ((1 + ρ1) ^ 3 - (1 + ρ0) ^ 3) - ((1 + ρ3) ^ 3 - (1 + ρ0) ^ 3))) := by
      rw [hr0_c3, hr1_c3, hr3_c3]
      linear_combination
        -HahnSeries.single (-3 * sp) 1 * (1 + ρ0) ^ 3 * hCF_0 -
        2 * HahnSeries.single (-3 * sp) 1 * (1 + ρ1) ^ 3 * hCF_1 -
        HahnSeries.single (-3 * sp) 1 * (1 + ρ3) ^ 3 * hCF_3
    linear_combination hC_part
  have hRuP_ge : ((-14 * k : ℤ) : WithTop ℤ) ≤ RuP.orderTop ∧
      RuP.coeff (-14 * k) = triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) ξu ξv := by
    dsimp only [RuP]
    have h1g : ((-14 * k : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * (uP - HahnSeries.C A)).orderTop := by
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [sp] at hsp_6k; omega :
          -14 * k ≤ (0 + -3 * (M.d 0).order) + 4 * k)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huP_sub_ge)
    have h2g : ((-14 * k : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3 * (vP - HahnSeries.C B)).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : -14 * k ≤ -3 * sp + 4 * k)).trans
        (orderTop_mul_ge hr1_3.1 hvP_sub_ge)
    have h3g : ((-14 * k : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * (v3P - HahnSeries.C (B - A))).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : -14 * k ≤ -3 * sp + 4 * k)).trans
        (orderTop_mul_ge hr3_3.1 hv3P_sub_ge)
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huP_sub_ge
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvP_sub_ge
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3P_sub_ge
    have hidx : -3 * sp + 4 * k = -14 * k := by omega
    rw [show -3 * (M.d 0).order + 4 * k = -14 * k by dsimp only [sp] at hsp_6k; omega, hr0_3.2] at hc0
    rw [hidx, hr1_3.2] at hc1
    rw [hidx, hr3_3.2] at hc3
    have hu4 : (uP - HahnSeries.C A).coeff (4 * k) = ξu := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    have hv4 : (vP - HahnSeries.C B).coeff (4 * k) = ξv := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    have hv34 : (v3P - HahnSeries.C (B - A)).coeff (4 * k) = ξv - ξu := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
          sub_zero, hv3P_eq, HahnSeries.coeff_sub]
    refine ⟨orderTop_add_ge (orderTop_sub_ge h1g h2g) h3g, ?_⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sub,
        hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc0, hc1, hc3, hu4, hv4, hv34]
    dsimp only [triFu, κ0, sp]; ring
  have hRvP_ge : ((-14 * k : ℤ) : WithTop ℤ) ≤ RvP.orderTop ∧
      RvP.coeff (-14 * k) = triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) ξu ξv := by
    dsimp only [RvP]
    have h1g : ((-14 * k : ℤ) : WithTop ℤ) ≤ (-(M.r 0) ^ 3 * (uP - HahnSeries.C A)).orderTop := by
      rw [orderTop_neg_mul_eq]
      exact (WithTop.coe_le_coe.mpr (by dsimp only [sp] at hsp_6k; omega :
          -14 * k ≤ -3 * (M.d 0).order + 4 * k)).trans
        (orderTop_mul_ge hr0_3.1 huP_sub_ge)
    have h2g : ((-14 * k : ℤ) : WithTop ℤ) ≤ (2 * (M.r 1) ^ 3 * (vP - HahnSeries.C B)).orderTop := by
      rw [h2_C]
      exact (WithTop.coe_le_coe.mpr (by omega : -14 * k ≤ (0 + -3 * sp) + 4 * k)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_3.1) hvP_sub_ge)
    have h3g : ((-14 * k : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * (v3P - HahnSeries.C (B - A))).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : -14 * k ≤ -3 * sp + 4 * k)).trans
        (orderTop_mul_ge hr3_3.1 hv3P_sub_ge)
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huP_sub_ge
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvP_sub_ge
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3P_sub_ge
    have hidx : -3 * sp + 4 * k = -14 * k := by omega
    rw [show -3 * (M.d 0).order + 4 * k = -14 * k by dsimp only [sp] at hsp_6k; omega, hr0_3.2] at hc0
    rw [hidx, hr1_3.2] at hc1
    rw [hidx, hr3_3.2] at hc3
    have hu4 : (uP - HahnSeries.C A).coeff (4 * k) = ξu := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    have hv4 : (vP - HahnSeries.C B).coeff (4 * k) = ξv := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    have hv34 : (v3P - HahnSeries.C (B - A)).coeff (4 * k) = ξv - ξu := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
          sub_zero, hv3P_eq, HahnSeries.coeff_sub]
    refine ⟨orderTop_sub_ge (orderTop_sub_ge h1g h2g) h3g, ?_⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_neg_mul, hc0, hu4,
        h2_C, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc1, hc3, hv4, hv34]
    dsimp only [triFv, κ0, sp]; ring
  have hwP_tail_ge : ((-2 * k : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wP + EvP).orderTop :=
    orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (by dsimp only [sq] at hsq_2k; omega :
          -2 * k ≤ -3 * (M.d 5).order + 2 * (M.d 5).order)).trans
        (orderTop_mul_ge hr5_3.1 hwP_ge))
      ((WithTop.coe_le_coe.mpr (by omega : -2 * k ≤ 0)).trans hEvP)
  -- Induction proving `4 * k ≤ Δv.orderTop`:
  have hΔv_step : ∀ m : ℕ, ((m + 1 : ℤ) : WithTop ℤ) ≤ Δv.orderTop →
      (m + 1 : ℤ) < 4 * k → ((m + 2 : ℤ) : WithTop ℤ) ≤ Δv.orderTop := by
    intro m hm_ge hm_lt
    let h : ℤ := (m : ℤ) + 1
    have hh1 : 1 ≤ h := by dsimp only [h]; omega
    have hh_lt : h < 4 * k := hm_lt
    have hδ10_ge : ((h : ℤ) : WithTop ℤ) ≤ (δ1 - δ0).orderTop := by
      rw [show δ1 - δ0 = ((δ1 - δ0) - HahnSeries.C (bv⁻¹) * Δv) + HahnSeries.C (bv⁻¹) * Δv by ring]
      exact orderTop_add_ge ((WithTop.coe_le_coe.mpr hh_lt.le).trans hR10_ge)
        ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hm_ge))
    have hδ30_ge : ((h : ℤ) : WithTop ℤ) ≤ (δ3 - δ0).orderTop := by
      rw [show δ3 - δ0 = ((δ3 - δ0) - HahnSeries.C (cv⁻¹) * Δv) + HahnSeries.C (cv⁻¹) * Δv by ring]
      exact orderTop_add_ge ((WithTop.coe_le_coe.mpr hh_lt.le).trans hR30_ge)
        ((WithTop.coe_le_coe.mpr (by omega : h ≤ 0 + h)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hm_ge))
    have hδ10_c : (δ1 - δ0).coeff h = bv⁻¹ * Δv.coeff h := by
      rw [show δ1 - δ0 = ((δ1 - δ0) - HahnSeries.C (bv⁻¹) * Δv) + HahnSeries.C (bv⁻¹) * Δv by ring,
          HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hh_lt).trans_le hR10_ge), zero_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    have hδ30_c : (δ3 - δ0).coeff h = cv⁻¹ * Δv.coeff h := by
      rw [show δ3 - δ0 = ((δ3 - δ0) - HahnSeries.C (cv⁻¹) * Δv) + HahnSeries.C (cv⁻¹) * Δv by ring,
          HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hh_lt).trans_le hR30_ge), zero_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    obtain ⟨_, _, _, hc10⟩ := diff_inv_sqrt_cube_at_order hh1 hρ0_1 hρ1_1 hrel0 hrel1 hδ10_ge
    obtain ⟨_, _, _, hc30⟩ := diff_inv_sqrt_cube_at_order hh1 hρ0_1 hρ3_1 hrel0 hrel3 hδ30_ge
    rw [hδ10_c] at hc10; rw [hδ30_c] at hc30
    -- Evaluate `Dt^2 uP` and `Dt^2 vP` at `-3 * sp + h` (`< -14 * k`):
    have hlhs_u : (M.Dt (M.Dt uP)).coeff (-3 * sp + h) = 0 := by
      rw [hnorm.coeff_Dt_sq, show (-3 * sp + h + 2 * M.m_t : ℤ) = h by omega,
          (hP_van h hh1 hh_lt).1, mul_zero]
    have hlhs_v : (M.Dt (M.Dt vP)).coeff (-3 * sp + h) = 0 := by
      rw [hnorm.coeff_Dt_sq, show (-3 * sp + h + 2 * M.m_t : ℤ) = h by omega,
          (hP_van h hh1 hh_lt).2, mul_zero]
    have hlt14 : -3 * sp + h < -14 * k := by omega
    have hcu_eq := hlhs_u
    rw [hNP_u_dec, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt14).trans_le hRuP_ge.1),
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * sp + h < 0)).trans_le hEuP),
        add_zero, add_zero, HahnSeries.coeff_single_mul,
        show (-3 * sp + h - -3 * sp : ℤ) = h by omega, one_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_add, hc10, hc30] at hcu_eq
    have hcv_eq2 := hlhs_v
    rw [hNP_v_dec, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt14).trans_le hRvP_ge.1),
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * sp + h < -2 * k)).trans_le hwP_tail_ge),
        add_zero, add_zero, HahnSeries.coeff_single_mul,
        show (-3 * sp + h - -3 * sp : ℤ) = h by omega, one_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_sub, h2_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc10, hc30] at hcv_eq2
    have hsum_0 : (-(9 : κ) * (2 : κ)⁻¹ * F0 * bv⁻¹) * Δv.coeff h = 0 := by
      linear_combination hcu_eq + hcv_eq2
    have hΔh_0 : Δv.coeff h = 0 :=
      (mul_eq_zero.mp hsum_0).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hF0_ne) (inv_ne_zero hbv_ne))
    have hsucc := succ_le_orderTop_of_coeff_eq_zero hm_ge hΔh_0
    rwa [show (m + 1 + 1 : ℤ) = m + 2 by omega] at hsucc
  have hΔv_nat : ∀ m : ℕ, (m : ℤ) < 4 * k → ((m + 1 : ℤ) : WithTop ℤ) ≤ Δv.orderTop := by
    intro m
    induction m with
    | zero => intro _; simpa using hΔv_1
    | succ m ih =>
      intro hlt
      have hm_ge := ih (by push_cast at hlt; omega)
      have hst := hΔv_step m hm_ge (by push_cast at hlt ⊢; exact hlt)
      rwa [show ((m : ℤ) + 2 : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; omega] at hst
  have hΔv_4k : ((4 * k : ℤ) : WithTop ℤ) ≤ Δv.orderTop := by
    let m0 : ℕ := (4 * k - 1).toNat
    have hm0_eq : (m0 : ℤ) = 4 * k - 1 := Int.toNat_of_nonneg (by omega)
    have h := hΔv_nat m0 (by omega)
    rwa [hm0_eq, show (4 * k - 1 + 1 : ℤ) = 4 * k by omega] at h
  -- Step 4: Evaluate `M.hr_sum` at `-2 * k`, `(Dt^2 uP, Dt^2 vP)` at `-14 * k`, and `(Dt^2 uM, Dt^2 vM)` at `-6 * k`:
  have hδ10_4k : ((4 * k : ℤ) : WithTop ℤ) ≤ (δ1 - δ0).orderTop := by
    rw [show δ1 - δ0 = ((δ1 - δ0) - HahnSeries.C (bv⁻¹) * Δv) + HahnSeries.C (bv⁻¹) * Δv by ring]
    exact orderTop_add_ge hR10_ge
      ((WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) hΔv_4k))
  have hδ30_4k : ((4 * k : ℤ) : WithTop ℤ) ≤ (δ3 - δ0).orderTop := by
    rw [show δ3 - δ0 = ((δ3 - δ0) - HahnSeries.C (cv⁻¹) * Δv) + HahnSeries.C (cv⁻¹) * Δv by ring]
    exact orderTop_add_ge hR30_ge
      ((WithTop.coe_le_coe.mpr (by omega : 4 * k ≤ 0 + 4 * k)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) hΔv_4k))
  let d10 : κ := (δ1 - δ0).coeff (4 * k)
  let d30 : κ := (δ3 - δ0).coeff (4 * k)
  obtain ⟨_, hρ10_4k, _, hc10_4k⟩ :=
    diff_inv_sqrt_cube_at_order (by omega : 1 ≤ 4 * k) hρ0_1 hρ1_1 hrel0 hrel1 hδ10_4k
  obtain ⟨_, hρ30_4k, _, hc30_4k⟩ :=
    diff_inv_sqrt_cube_at_order (by omega : 1 ≤ 4 * k) hρ0_1 hρ3_1 hrel0 hrel3 hδ30_4k
  -- 1) Potential `M.hr_sum` at `-2 * k = -sp + 4 * k`:
  have hpot_d10_d30 : κ1 * d10 + κ3 * d30 = 2 * κ5 := by
    have hidx_pot : -2 * k = -sp + 4 * k := by omega
    have hr013 : (M.r 0).coeff (-2 * k) + (M.r 1).coeff (-2 * k) + (M.r 3).coeff (-2 * k) =
        -(2 : κ)⁻¹ * (κ1 * d10 + κ3 * d30) := by
      rw [hidx_pot, hr0_coeff (4 * k) (by omega), hr1_coeff (4 * k) (by omega),
          hr3_coeff (4 * k) (by omega)]
      change κ0 * ρ0.coeff (4 * k) + κ1 * ρ1.coeff (4 * k) + κ3 * ρ3.coeff (4 * k) = _
      have hr10 : ρ1.coeff (4 * k) - ρ0.coeff (4 * k) = -(2 : κ)⁻¹ * d10 := by
        rw [← HahnSeries.coeff_sub]; exact hρ10_4k
      have hr30 : ρ3.coeff (4 * k) - ρ0.coeff (4 * k) = -(2 : κ)⁻¹ * d30 := by
        rw [← HahnSeries.coeff_sub]; exact hρ30_4k
      dsimp only [κ0, κ1, κ3, sp]
      linear_combination
        (ρ0.coeff (4 * k)) * hκ_sum + κ1 * hr10 + κ3 * hr30
    have ho0 : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-2 * k) = 0 := fun e he0 => by
      have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, he0, neg_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -2 * k < 0)).trans_le hge)
    have hr5_2k : (M.r 5).coeff (-2 * k) = κ5 := by
      dsimp only [κ5, sq] at hsq_2k ⊢
      rw [hsq_2k, show (-2 * k : ℤ) = -(2 * k) by omega]
    have hsum := congrArg (fun f : LaurentSeries κ => f.coeff (-2 * k)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-2 * k) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    rw [Fin.sum_univ_six] at hsum
    simp only [HahnSeries.coeff_add, ho0 2 hn2, ho0 4 hn4, hr5_2k, hrhs] at hsum
    linear_combination 2 * hr013 - 2 * hsum
  -- 2) `(Dt^2 uP, Dt^2 vP)` at `-14 * k` paired with `(au, bv)`:
  have hc10' : ((1 + ρ1) ^ 3 - (1 + ρ0) ^ 3).coeff (4 * k) = -(3 : κ) * (2 : κ)⁻¹ * d10 := hc10_4k
  have hc30' : ((1 + ρ3) ^ 3 - (1 + ρ0) ^ 3).coeff (4 * k) = -(3 : κ) * (2 : κ)⁻¹ * d30 := hc30_4k
  have hP_14k : -(20 : κ) * (81 : κ)⁻¹ * triIP au bv ξu ξv =
      triIP (triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv)
            (triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv) ξu ξv + 9 * κ5 := by
    have hlam : ((((9 * k : ℤ) : κ)⁻¹) ^ 2 * ((4 * k : ℤ) : κ) * (((-5 * k : ℤ) : κ))) =
        -(20 : κ) * (81 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]; ring
    have hlhs_u : (M.Dt (M.Dt uP)).coeff (-14 * k) = -(20 : κ) * (81 : κ)⁻¹ * ξu := by
      have hc := hnorm.coeff_Dt_sq uP (-14 * k)
      rw [hmt_9k, show (-14 * k + 2 * (9 * k) : ℤ) = 4 * k by omega,
          show (-14 * k + 9 * k : ℤ) = -5 * k by omega, hlam] at hc
      exact hc
    have hlhs_v : (M.Dt (M.Dt vP)).coeff (-14 * k) = -(20 : κ) * (81 : κ)⁻¹ * ξv := by
      have hc := hnorm.coeff_Dt_sq vP (-14 * k)
      rw [hmt_9k, show (-14 * k + 2 * (9 * k) : ℤ) = 4 * k by omega,
          show (-14 * k + 9 * k : ℤ) = -5 * k by omega, hlam] at hc
      exact hc
    have hrhs_u := hlhs_u
    rw [hNP_u_dec, HahnSeries.coeff_add, HahnSeries.coeff_add, hRuP_ge.2,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -14 * k < 0)).trans_le hEuP), add_zero,
        HahnSeries.coeff_single_mul, show (-14 * k - -3 * sp : ℤ) = 4 * k by omega, one_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_add, hc10', hc30'] at hrhs_u
    have hrhs_v := hlhs_v
    rw [hNP_v_dec, HahnSeries.coeff_add, HahnSeries.coeff_add, hRvP_ge.2,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -14 * k < -2 * k)).trans_le hwP_tail_ge), add_zero,
        HahnSeries.coeff_single_mul, show (-14 * k - -3 * sp : ℤ) = 4 * k by omega, one_mul,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_sub, h2_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc10', hc30'] at hrhs_v
    have hsym : triIP (triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) ξu ξv)
                      (triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) ξu ξv) au bv =
                triIP (triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv)
                      (triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv) ξu ξv := by
      dsimp only [triIP, triFu, triFv]; ring
    rw [← hsym]
    dsimp only [triIP]
    rw [hcv_eq] at hF0_cv
    linear_combination
      -(2 * au - bv) * hrhs_u - (2 * bv - au) * hrhs_v -
      (9 : κ) * (2 : κ)⁻¹ * d10 * hF0_bv +
      (9 : κ) * (2 : κ)⁻¹ * d30 * hF0_cv +
      (9 : κ) * (2 : κ)⁻¹ * hpot_d10_d30
  -- 3) `(Dt^2 uM, Dt^2 vM)` at `-6 * k` paired with `(ξu, ξv)`:
  have hM_6k : triIP (triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv)
                     (triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv) ξu ξv =
      (36 : κ) * (81 : κ)⁻¹ * triIP au bv ξu ξv + 3 * κ5 := by
    have hlam : ((((9 * k : ℤ) : κ)⁻¹) ^ 2 * ((12 * k : ℤ) : κ) * ((3 * k : ℤ) : κ)) =
        (36 : κ) * (81 : κ)⁻¹ := by push_cast; field_simp [hk_ne_κ]; ring
    have hau12 : uM.coeff (12 * k) = au := by
      dsimp only [au, sp] at hsp_6k ⊢; rw [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring]
    have hbv12 : vM.coeff (12 * k) = bv := by
      dsimp only [bv, sp] at hsp_6k ⊢; rw [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring]
    have hcv12 : v3M.coeff (12 * k) = bv - au := by
      rw [← hcv_eq]; dsimp only [cv, sp] at hsp_6k ⊢; rw [hsp_6k, show (2 * (6 * k) : ℤ) = 12 * k by ring]
    have hlhs_u : (M.Dt (M.Dt uM)).coeff (-6 * k) = (36 : κ) * (81 : κ)⁻¹ * au := by
      have hc := hnorm.coeff_Dt_sq uM (-6 * k)
      rw [hmt_9k, show (-6 * k + 2 * (9 * k) : ℤ) = 12 * k by omega,
          show (-6 * k + 9 * k : ℤ) = 3 * k by omega, hlam, hau12] at hc
      exact hc
    have hlhs_v : (M.Dt (M.Dt vM)).coeff (-6 * k) = (36 : κ) * (81 : κ)⁻¹ * bv := by
      have hc := hnorm.coeff_Dt_sq vM (-6 * k)
      rw [hmt_9k, show (-6 * k + 2 * (9 * k) : ℤ) = 12 * k by omega,
          show (-6 * k + 9 * k : ℤ) = 3 * k by omega, hlam, hbv12] at hc
      exact hc
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvM_ge
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3M_ge
    have hc5 := coeff_mul_at_sum_orderTop hr5_3.1 hwM_nn
    have hidxM : -3 * sp + 2 * sp = -6 * k := by omega
    rw [show -3 * (M.d 0).order + 2 * (M.d 0).order = -6 * k by dsimp only [sp] at hsp_6k; omega,
        hr0_3.2, show uM.coeff (2 * (M.d 0).order) = au from rfl] at hc0
    rw [hidxM, hr1_3.2, show vM.coeff (2 * sp) = bv from rfl] at hc1
    rw [hidxM, hr3_3.2, show v3M.coeff (2 * sp) = cv from rfl, hcv_eq] at hc3
    rw [show -3 * (M.d 5).order + 0 = -6 * k by dsimp only [sq] at hsq_2k; omega,
        hr5_3.2, show wM.coeff 0 = D from rfl] at hc5
    have hrhs_u := hlhs_u
    dsimp only [uM, vM, v3M] at hNM_u hc0 hc1 hc3
    rw [hNM_u, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -6 * k < 0)).trans_le hEuM), add_zero,
        HahnSeries.coeff_add, HahnSeries.coeff_sub,
        hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc0, hc1, hc3] at hrhs_u
    have hrhs_v := hlhs_v
    dsimp only [uM, vM, v3M, wM] at hNM_v hc5
    rw [hNM_v, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -6 * k < 0)).trans_le hEvM), add_zero,
        HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        coeff_neg_mul, h2_C, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc0, hc1, hc3, hc5] at hrhs_v
    have hdwD_k5 : κ5 ^ 3 * D * dw = κ5 := by
      have hi5 : κ5 * κ5⁻¹ = 1 := mul_inv_cancel₀ hκ5_ne
      calc κ5 ^ 3 * D * dw = κ5 ^ 3 * (dw * D) := by ring
        _ = (κ5 * κ5⁻¹) ^ 2 * κ5 := by rw [hdw_D]; ring
        _ = κ5 := by rw [hi5]; ring
    dsimp only [triIP, triFu, triFv, κ0, κ5, sp, sq] at hrhs_u hrhs_v hdwD_k5 ⊢
    linear_combination
      (2 * ξu - ξv) * hrhs_u + (2 * ξv - ξu) * hrhs_v -
      (((M.r 5).coeff (-(M.d 5).order)) ^ 3 * D) * h2ξv_ξu + 3 * hdwD_k5
  have h18_κ5 : (18 : κ) * κ5 = 0 := by
    linear_combination
      -hP_14k - hM_6k - (56 : κ) * (81 : κ)⁻¹ * htriIP_243_28
  exact mul_ne_zero (by norm_num) hκ5_ne h18_κ5

set_option maxHeartbeats 1000000 in
/-- Excludes a uniform attached triangle (`s0 = s1 = s3 = sp`, `s5 = sq < sp`, `s2 = s4 = 0`,
distinct limiting positions) when `2 * M.m_t ≤ 3 * sp` (`saari_equal_mass.tex:3869–3976`,
`0 sorry`). -/
private lemma no_attached_triangle_uniform_high (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (_hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (_hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (hs10 : (M.d 1).order = (M.d 0).order)
    (hs30 : (M.d 3).order = (M.d 0).order)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hv3P0 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0)
    (hwM0 : (M.qM 3 - M.qM 2).coeff 0 ≠ 0)
    (hsq_lt : (M.d 5).order < (M.d 0).order)
    (h2mt_le : 2 * M.m_t ≤ 3 * (M.d 0).order) : False := by
  obtain ⟨EuP, EvP, _, _, _, EuM, EvM, _, _, _,
    hEuP, hEvP, _, _, _, hEuM, hEvM, _, _, _,
    ⟨hNP_u, hNP_v, _, _, _⟩, ⟨hNM_u, hNM_v, _, _, _⟩⟩ := M.att_newton_split_pm hn2 hn4
  let sp := (M.d 0).order; let sq := (M.d 5).order
  have hsp_pos : 1 ≤ sp := hz0
  have hsq_pos : 1 ≤ sq := hz5
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let v3P := M.qP 2 - M.qP 1; let v3M := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  have hv3P_eq : v3P = vP - uP := by dsimp only [v3P, vP, uP]; ring
  have hv3M_eq : v3M = vM - uM := by dsimp only [v3M, vM, uM]; ring
  let A : κ := uP.coeff 0; let B : κ := vP.coeff 0; let D : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hv3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ v3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, huP0⟩
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hv3P_ne, hv3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hv3P_nn, hv3P0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hv3_prod : v3P * v3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hw_prod : wP * wM = M.ZL 5 := (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨huM_ge, _⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 (hZ_ge 0) hu_prod
  obtain ⟨hvM_ge0, _⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hv3M_ge0, _⟩ := orderTop_and_coeff_of_mul_eq hv3P_ne hv3P_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, _⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 5)
    (by rw [mul_comm]; exact hw_prod)
  rw [sub_zero] at huM_ge hvM_ge0 hv3M_ge0 hwP_ge
  have hvM_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rwa [hs10] at hvM_ge0
  have hv3M_ge : ((2 * sp : ℤ) : WithTop ℤ) ≤ v3M.orderTop := by rwa [hs30] at hv3M_ge0
  let κ0 : κ := (M.r 0).coeff (-sp)
  let κ1 : κ := (M.r 1).coeff (-sp)
  let κ3 : κ := (M.r 3).coeff (-sp)
  let κ5 : κ := (M.r 5).coeff (-sq)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp only [κ0, sp]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp only [κ1, sp]; rw [← hs10, ← (M.order_r_and_coeff 1).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp only [κ3, sp]; rw [← hs30, ← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ5_ne : κ5 ≠ 0 := by
    dsimp only [κ5, sq]; rw [← (M.order_r_and_coeff 5).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 5)
  let au : κ := uM.coeff (2 * sp)
  let bv : κ := vM.coeff (2 * sp)
  let cv : κ := v3M.coeff (2 * sp)
  have hcv_eq : cv = bv - au := by dsimp only [cv, bv, au]; rw [hv3M_eq, HahnSeries.coeff_sub]
  have hA_au : A * au = (κ0⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop huP_nn huM_ge
    rw [zero_add, hu_prod, (M.order_ZL_and_coeff 0).2] at hcm; exact hcm.symm
  have hB_bv : B * bv = (κ1⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    have hZ1 := (M.order_ZL_and_coeff 1).2
    rw [hs10] at hZ1
    rw [zero_add, hv_prod] at hcm
    exact hcm.symm.trans hZ1
  have hBA_cv : (B - A) * cv = (κ3⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hv3P_nn hv3M_ge
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    have hZ3 := (M.order_ZL_and_coeff 3).2
    rw [hs30] at hZ3
    rw [zero_add, hv3P_0, hv3_prod] at hcm
    exact hcm.symm.trans hZ3
  have hau_ne : au ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hA_au; exact pow_ne_zero 2 (inv_ne_zero hκ0_ne) hA_au.symm
  have hbv_ne : bv ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hB_bv; exact pow_ne_zero 2 (inv_ne_zero hκ1_ne) hB_bv.symm
  obtain ⟨huM_ne, huM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huM_ge, hau_ne⟩
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hbv_ne⟩
  have hr_pow3 := M.r_pow3_orderTop_and_coeff
  have hr0_3 := hr_pow3 0
  have hr1_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
      ((M.r 1) ^ 3).coeff (-3 * sp) = κ1 ^ 3 := by
    have h := hr_pow3 1; rwa [hs10] at h
  have hr3_3 : (((-3 * sp : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
      ((M.r 3) ^ 3).coeff (-3 * sp) = κ3 ^ 3 := by
    have h := hr_pow3 3; rwa [hs30] at h
  have hr5_3 := hr_pow3 5
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  have h2_C : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
    (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
  -- 1. Potential `M.hr_sum` at `-sp` (`sq < sp`) gives `κ0 + κ1 + κ3 = 0`:
  have hκ_sum : κ0 + κ1 + κ3 = 0 := by
    have hsum := congrArg (fun f : LaurentSeries κ => f.coeff (-sp)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-sp) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ (e : Fin 6), (M.d e).order < sp → (M.r e).coeff (-sp) = 0 := fun e hlt => by
      have hge : ((1 - sp : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, WithTop.coe_le_coe]; omega
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -sp < 1 - sp)).trans_le hge)
    rw [Fin.sum_univ_six] at hsum
    simp only [HahnSeries.coeff_add,
      ho 2 (by rw [hn2]; omega),
      ho 4 (by rw [hn4]; omega),
      ho 5 hsq_lt, add_zero, hrhs] at hsum
    exact hsum
  -- 2. `(Dt^2 uP, Dt^2 vP)` at `-3 * sp ≤ -2 * M.m_t < 1 - 2 * M.m_t` gives `triFu ... A B = 0` and `triFv ... A B = 0`:
  have hFuP0 : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B = 0 := by
    have hlhs0 : (M.Dt (M.Dt uP)).coeff (-3 * sp) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
            -3 * sp < 1 - 2 * M.m_t)).trans_le (hnorm.orderTop_Dt_sq_of_holo huP_nn))
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huP_nn
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvP_nn
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3P_nn
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    rw [add_zero, hr0_3.2] at hc0
    rw [add_zero, hr1_3.2] at hc1
    rw [add_zero, hr3_3.2, hv3P_0] at hc3
    dsimp only [uP, vP, v3P] at hNP_u hc0 hc1 hc3
    rw [hNP_u, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * sp < 0)).trans_le hEuP), add_zero,
        HahnSeries.coeff_add, HahnSeries.coeff_sub,
        hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc0, hc1, hc3] at hlhs0
    dsimp only [triFu, κ0, A, B, sp] at hlhs0 ⊢
    linear_combination hlhs0
  have hFvP0 : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B = 0 := by
    have hlhs0 : (M.Dt (M.Dt vP)).coeff (-3 * sp) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
            -3 * sp < 1 - 2 * M.m_t)).trans_le (hnorm.orderTop_Dt_sq_of_holo hvP_nn))
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huP_nn
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvP_nn
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3P_nn
    have hv3P_0 : v3P.coeff 0 = B - A := by rw [hv3P_eq, HahnSeries.coeff_sub]
    rw [add_zero, hr0_3.2] at hc0
    rw [add_zero, hr1_3.2] at hc1
    rw [add_zero, hr3_3.2, hv3P_0] at hc3
    have hwP_tail : ((-sq : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wP + EvP).orderTop :=
      orderTop_add_ge
        ((WithTop.coe_le_coe.mpr (by dsimp only [sq]; omega :
            -sq ≤ -3 * (M.d 5).order + 2 * (M.d 5).order)).trans
          (orderTop_mul_ge hr5_3.1 hwP_ge))
        ((WithTop.coe_le_coe.mpr (by omega : -sq ≤ 0)).trans hEvP)
    dsimp only [uP, vP, v3P, wP] at hNP_v hc0 hc1 hc3 hwP_tail
    rw [show - (M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - 2 * (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) -
          (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) + (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + EvP =
        (-(M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - 2 * (M.r 1) ^ 3 * (M.qP 2 - M.qP 0) -
          (M.r 3) ^ 3 * (M.qP 2 - M.qP 1)) +
        ((M.r 5) ^ 3 * (M.qP 3 - M.qP 2) + EvP) by ring] at hNP_v
    rw [hNP_v, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * sp < -sq)).trans_le hwP_tail), add_zero,
        HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        coeff_neg_mul, h2_C, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hc0, hc1, hc3] at hlhs0
    dsimp only [triFv, κ0, A, B, sp] at hlhs0 ⊢
    linear_combination hlhs0
  -- 3. `Dt^2 uM` has `-sp ≤ orderTop` and coeff `triFu ... au bv` at `-sp`:
  have hDt_uM : (((-sp : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop) ∧
      (M.Dt (M.Dt uM)).coeff (-sp) = triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv := by
    have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
    have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvM_ge
    have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3M_ge
    rw [show -3 * (M.d 0).order + 2 * (M.d 0).order = -sp by dsimp only [sp]; omega, hr0_3.2] at hc0
    rw [show -3 * sp + 2 * sp = -sp by omega, hr1_3.2] at hc1
    rw [show -3 * sp + 2 * sp = -sp by omega, hr3_3.2,
        show v3M.coeff (2 * sp) = cv from rfl, hcv_eq] at hc3
    refine ⟨?_, ?_⟩
    · rw [hNM_u]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -sp ≤ 0)).trans hEuM)
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ (0 + -3 * sp) + 2 * sp)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr1_3.1 hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : -sp ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr3_3.1 hv3M_ge)
    · dsimp only [uM, vM, v3M] at hNM_u hc0 hc1 hc3
      rw [hNM_u, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -sp < 0)).trans_le hEuM), add_zero,
          HahnSeries.coeff_add, HahnSeries.coeff_sub,
          hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          hc0, hc1, hc3]
      dsimp only [triFu, κ0, au, bv, sp]; ring
  have h2sp_ne_mt : 2 * sp ≠ M.m_t := by dsimp only [sp]; omega
  obtain ⟨_, huM_Dt_ord, huM_Dt_c, huM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne
    (by rw [huM_ord]; omega) (by rw [huM_ord]; exact h2sp_ne_mt)
  obtain ⟨_, hvM_Dt_ord, hvM_Dt_c, hvM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t hvM_ne
    (by rw [hvM_ord]; omega) (by rw [hvM_ord]; exact h2sp_ne_mt)
  rw [huM_ord] at huM_Dt_ord huM_Dt_c huM_Dt_ne
  rw [hvM_ord] at hvM_Dt_ord hvM_Dt_c hvM_Dt_ne
  -- 4. Trichotomy on `sp` vs `3 * sq`:
  rcases lt_trichotomy sp (3 * sq) with hsp_lt_3sq | hsp_eq_3sq | h3sq_lt_sp
  · -- `sp < 3 * sq` (`-3 * sq < -sp`): `+ r_5^3 * wM` uniquely dominates `Dt^2 vM` at `-3 * sq`:
    have hrem : ((-3 * sq + 1 : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_)
        ((WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ 0)).trans hEvM)
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr0_3.1 huM_ge)
      · rw [h2_C]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ (0 + -3 * sp) + 2 * sp)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_3.1) hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : -3 * sq + 1 ≤ -3 * sp + 2 * sp)).trans
          (orderTop_mul_ge hr3_3.1 hv3M_ge)
    have hdom_ge : ((-3 * sq : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM).orderTop := by
      rw [show (-3 * sq : ℤ) = -3 * sq + 0 by omega]; exact orderTop_mul_ge hr5_3.1 hwM_nn
    have hdom_c : ((M.r 5) ^ 3 * wM).coeff (-3 * sq) = κ5 ^ 3 * D := by
      have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwM_nn
      rw [add_zero, hr5_3.2] at hcm; exact hcm
    have hrew : M.Dt (M.Dt vM) = (M.r 5) ^ 3 * wM +
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * v3M + EvM) := by
      dsimp only [uM, vM, v3M, wM] at hNM_v ⊢; rw [hNM_v]; ring
    have hvM_ge_3sq : ((-3 * sq : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    have hvM_ne_3sq : (M.Dt (M.Dt vM)).coeff (-3 * sq) ≠ 0 := by
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
      exact mul_ne_zero (pow_ne_zero 3 hκ5_ne) hwM0
    have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge_3sq, hvM_ne_3sq⟩).2
    rw [hvM_Dt_ord] at ho
    exact huM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [sp, sq] at ho hsp_lt_3sq ⊢; omega :
          2 * (M.d 0).order - 2 * M.m_t < -sp)).trans_le hDt_uM.1))
  · -- `sp = 3 * sq`: split on `2 * M.m_t < 3 * sp` (Subcase II.4) vs `2 * M.m_t = 3 * sp` (Subcase II.5):
    rcases lt_or_eq_of_le h2mt_le with h2mt_lt | h2mt_eq
    · -- Subcase II.4 (`sp = 3 * sq` and `2 * M.m_t < 3 * sp`, `saari_equal_mass.tex:3887–3898`):
      have hlhs_u0 : (M.Dt (M.Dt uM)).coeff (-sp) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
              -sp < 2 * (M.d 0).order - 2 * M.m_t)).trans_le
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero
                  (HahnSeries.ne_zero_of_coeff_ne_zero huM_Dt_ne), huM_Dt_ord]))
      have hlhs_v0 : (M.Dt (M.Dt vM)).coeff (-sp) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
              -sp < 2 * (M.d 0).order - 2 * M.m_t)).trans_le
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero
                  (HahnSeries.ne_zero_of_coeff_ne_zero hvM_Dt_ne), hvM_Dt_ord]))
      have hFuM0 : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = 0 := by
        rw [← hDt_uM.2]; exact hlhs_u0
      have hFvM_D : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv + κ5 ^ 3 * D = 0 := by
        have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
        have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvM_ge
        have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3M_ge
        have hc5 := coeff_mul_at_sum_orderTop hr5_3.1 hwM_nn
        rw [show -3 * (M.d 0).order + 2 * (M.d 0).order = -sp by dsimp only [sp]; omega, hr0_3.2] at hc0
        rw [show -3 * sp + 2 * sp = -sp by omega, hr1_3.2] at hc1
        rw [show -3 * sp + 2 * sp = -sp by omega, hr3_3.2,
            show v3M.coeff (2 * sp) = cv from rfl, hcv_eq] at hc3
        rw [show -3 * (M.d 5).order + 0 = -sp by dsimp only [sp, sq] at hsp_eq_3sq ⊢; omega,
            hr5_3.2] at hc5
        dsimp only [uM, vM, v3M, wM] at hNM_v hc0 hc1 hc3 hc5
        rw [hNM_v, HahnSeries.coeff_add,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : -sp < 0)).trans_le hEvM), add_zero,
            HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            coeff_neg_mul, h2_C, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            hc0, hc1, hc3, hc5] at hlhs_v0
        dsimp only [triFv, κ0, κ5, au, bv, D, sp, sq] at hlhs_v0 ⊢
        linear_combination hlhs_v0
      -- Symmetric `triIP` identity forces `(2 * B - A) * κ5^3 * D = 0`, so `A = 2 * B`:
      have hIP_eq : (2 * B - A) * (κ5 ^ 3 * D) = 0 := by
        have hL := triIP_triFu_triFv_left (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B au bv
        have hR := triIP_triFu_triFv_right (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B au bv
        rw [hFuP0, hFvP0] at hL
        rw [hFuM0] at hR
        have hFvM_eq : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = -κ5 ^ 3 * D := by
          linear_combination hFvM_D
        rw [hFvM_eq] at hR
        dsimp only [triIP] at hL hR
        linear_combination hL - hR
      have hA_2B : A = 2 * B := by
        have h2BA : 2 * B - A = 0 :=
          (mul_eq_zero.mp hIP_eq).resolve_right (mul_ne_zero (pow_ne_zero 3 hκ5_ne) hwM0)
        linear_combination -h2BA
      obtain ⟨h01_P, h03_P⟩ := (triFu_triFv_eq_zero_iff (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B).mp
        ⟨hFuP0, hFvP0⟩
      rw [hA_2B] at h01_P h03_P
      have hk1_3 : κ1 ^ 3 + 2 * κ0 ^ 3 = 0 :=
        (mul_eq_zero.mp (show (κ1 ^ 3 + 2 * κ0 ^ 3) * B = 0 by linear_combination h01_P)).resolve_right hvP0
      have hk3_3 : κ3 ^ 3 + 2 * κ0 ^ 3 = 0 :=
        (mul_eq_zero.mp (show (κ3 ^ 3 + 2 * κ0 ^ 3) * B = 0 by linear_combination -h03_P)).resolve_right hvP0
      let r1 : κ := κ1 * κ0⁻¹
      have hi0 : κ0 * κ0⁻¹ = 1 := mul_inv_cancel₀ hκ0_ne
      have hi0_3 : κ0 ^ 3 * (κ0⁻¹) ^ 3 = 1 := by
        rw [← mul_pow, hi0, one_pow]
      have hr1_cube : r1 ^ 3 + 2 = 0 := by
        dsimp only [r1]
        linear_combination (κ0⁻¹) ^ 3 * hk1_3 - 2 * hi0_3
      have hr3_cube : (-1 - r1) ^ 3 + 2 = 0 := by
        have hk3_eq : κ3 = -κ0 - κ1 := by linear_combination hκ_sum
        rw [hk3_eq] at hk3_3
        dsimp only [r1]
        have h1 : ((-κ0 - κ1) * κ0⁻¹) ^ 3 + 2 = 0 := by
          linear_combination (κ0⁻¹) ^ 3 * hk3_3 - 2 * hi0_3
        have h2 : (-κ0 - κ1) * κ0⁻¹ = -1 - κ1 * κ0⁻¹ := by
          linear_combination -hi0
        rwa [h2] at h1
      have hquad : r1 ^ 2 + r1 - 1 = 0 := by
        apply mul_left_cancel₀ (by norm_num : (-3 : κ) ≠ 0)
        linear_combination hr1_cube + hr3_cube
      have hlin : 2 * r1 + 1 = 0 := by
        linear_combination hr1_cube - (r1 - 1) * hquad
      have h5 : (-5 : κ) = 0 := by
        linear_combination 4 * hquad - (2 * r1 + 1) * hlin
      norm_num at h5
    · -- Subcase II.5 (`sp = 3 * sq` and `2 * M.m_t = 3 * sp`):
      exact M.no_attached_triangle_uniform_p_eq_4_3 hnorm hn2 hn4 hz5 hs10 hs30
        huP0 hvP0 hv3P0 hwM0 hsp_eq_3sq h2mt_eq hκ_sum hFuP0 hFvP0
  · -- `3 * sq < sp` (`-sp < -3 * sq`): `+ r_5^3 * wM` has `orderTop ≥ -3 * sq > -sp`, so
    -- `(Dt^2 vM).coeff (-sp) = triFv (κ0^3) (κ1^3) (κ3^3) au bv`:
    have hvM_sp_c : (M.Dt (M.Dt vM)).coeff (-sp) = triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv := by
      have hc0 := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
      have hc1 := coeff_mul_at_sum_orderTop hr1_3.1 hvM_ge
      have hc3 := coeff_mul_at_sum_orderTop hr3_3.1 hv3M_ge
      rw [show -3 * (M.d 0).order + 2 * (M.d 0).order = -sp by dsimp only [sp]; omega, hr0_3.2] at hc0
      rw [show -3 * sp + 2 * sp = -sp by omega, hr1_3.2] at hc1
      rw [show -3 * sp + 2 * sp = -sp by omega, hr3_3.2,
          show v3M.coeff (2 * sp) = cv from rfl, hcv_eq] at hc3
      have htail : ((-3 * sq : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * wM + EvM).orderTop :=
        orderTop_add_ge
          ((WithTop.coe_le_coe.mpr (by dsimp only [sq]; omega :
              -3 * sq ≤ -3 * (M.d 5).order + 0)).trans
            (orderTop_mul_ge hr5_3.1 hwM_nn))
          ((WithTop.coe_le_coe.mpr (by omega : -3 * sq ≤ 0)).trans hEvM)
      dsimp only [uM, vM, v3M, wM] at hNM_v hc0 hc1 hc3 htail
      rw [show - (M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - 2 * (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) -
            (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + EvM =
          (-(M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - 2 * (M.r 1) ^ 3 * (M.qM 2 - M.qM 0) -
            (M.r 3) ^ 3 * (M.qM 2 - M.qM 1)) +
          ((M.r 5) ^ 3 * (M.qM 3 - M.qM 2) + EvM) by ring] at hNM_v
      rw [hNM_v, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -sp < -3 * sq)).trans_le htail), add_zero,
          HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          coeff_neg_mul, h2_C, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          hc0, hc1, hc3]
      dsimp only [triFv, κ0, au, bv, sp]; ring
    rcases lt_or_eq_of_le h2mt_le with h2mt_lt | h2mt_eq
    · -- `2 * M.m_t < 3 * sp`: `-sp < 2 * sp - 2 * M.m_t`, so both `triFu ... au bv = 0` and `triFv ... au bv = 0`!
      have hFuM0 : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = 0 := by
        rw [← hDt_uM.2]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
              -sp < 2 * (M.d 0).order - 2 * M.m_t)).trans_le
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero
                  (HahnSeries.ne_zero_of_coeff_ne_zero huM_Dt_ne), huM_Dt_ord]))
      have hFvM0 : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = 0 := by
        rw [← hvM_sp_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [sp]; omega :
              -sp < 2 * (M.d 0).order - 2 * M.m_t)).trans_le
            (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero
                  (HahnSeries.ne_zero_of_coeff_ne_zero hvM_Dt_ne), hvM_Dt_ord]))
      exact no_both_tri_zero_force hκ0_ne hκ1_ne hκ3_ne hA_au hB_bv
        (by rw [← hcv_eq]; exact hBA_cv) hFuP0 hFvP0 hFuM0 hFvM0
    · have hidx_sp : 2 * (M.d 0).order - 2 * M.m_t = -sp := by dsimp only [sp]; omega
      dsimp only [sp] at huM_Dt_c hvM_Dt_c hidx_sp
      rw [hidx_sp] at huM_Dt_c hvM_Dt_c
      let Λp : κ := (((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * (M.d 0).order : ℤ) : κ) *
        (((2 * (M.d 0).order - M.m_t : ℤ) : κ))
      have hΛp_ne : Λp ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega))))
            (Int.cast_ne_zero.mpr (by dsimp only [sp] at hsp_pos; omega)))
          (Int.cast_ne_zero.mpr (by dsimp only [sp] at hsp_pos; omega))
      have hFuM_Λ : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = Λp * au :=
        hDt_uM.2.symm.trans huM_Dt_c
      have hFvM_Λ : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) au bv = Λp * bv :=
        hvM_sp_c.symm.trans hvM_Dt_c
      have hIP_zero : Λp * ((κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2) = 0 := by
        have hL := triIP_triFu_triFv_left (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B au bv
        have hR := triIP_triFu_triFv_right (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) A B au bv
        rw [hFuP0, hFvP0] at hL
        rw [hFuM_Λ, hFvM_Λ] at hR
        dsimp only [triIP] at hL hR
        rw [hcv_eq] at hBA_cv
        linear_combination
          hR - hL - Λp * hA_au - Λp * hB_bv - Λp * hBA_cv
      have hinv2 : (κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2 = 0 :=
        (mul_eq_zero.mp hIP_zero).resolve_left hΛp_ne
      obtain ⟨_, _, _, hact⟩ :=
        equal_cubes_of_zero_sum_and_zero_inv_sq_sum hκ0_ne hκ1_ne hκ3_ne hκ_sum hinv2
      have h3A0 : -3 * κ0 ^ 3 * A = 0 := (hact A B).1.symm.trans hFuP0
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ0_ne)) huP0 h3A0

/-- **Master `4`-Zero Exclusion (`saari_equal_mass.tex:3768–4019`, `0 sorry`):**
No finite-shape `FiniteInertialLaurentModel κ` can have `4` vanishing distances. -/
theorem no_four_zeros [IsAlgClosed κ] (M : FiniteInertialLaurentModel κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (M.d e).order)
    (hmc4 : maskCount (fun e => decide (1 ≤ (M.d e).order)) = 4) : False := by
  obtain ⟨σ, hatt | hcyc⟩ := exists_perm_of_maskCount_eq_four' hmc4
  · obtain ⟨M1, _, hnorm1, _, _, _, hΦ_ord, _, _, _, hΦ_Zrd⟩ :=
      (M.perm σ).exists_normalizedTime
    have hd_eq : ∀ e : Fin 6, (M1.d e).order = ((M.perm σ).d e).order :=
      fun e => by rw [(hΦ_Zrd e).2.2, hΦ_ord]
    have hmask : ∀ e : Fin 6,
        decide (1 ≤ (M1.d e).order) = decide (e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 5) := fun e => by
      rw [hd_eq e]; exact hatt e
    have hfin1 : ∀ e : Fin 6, 0 ≤ (M1.d e).order := fun e => by
      rw [hd_eq e, M.perm_d]; exact hfin _
    have hz0 : 1 ≤ (M1.d 0).order := of_decide_eq_true (by rw [hmask 0]; decide)
    have hz1 : 1 ≤ (M1.d 1).order := of_decide_eq_true (by rw [hmask 1]; decide)
    have hz3 : 1 ≤ (M1.d 3).order := of_decide_eq_true (by rw [hmask 3]; decide)
    have hz5 : 1 ≤ (M1.d 5).order := of_decide_eq_true (by rw [hmask 5]; decide)
    have hn2 : (M1.d 2).order = 0 := by
      have hnot : ¬(1 ≤ (M1.d 2).order) := of_decide_eq_false (by rw [hmask 2]; decide)
      have := hfin1 2; omega
    have hn4 : (M1.d 4).order = 0 := by
      have hnot : ¬(1 ≤ (M1.d 4).order) := of_decide_eq_false (by rw [hmask 4]; decide)
      have := hfin1 4; omega
    -- Oriented dispatcher once `(N.qP 3 - N.qP 2).coeff 0 = 0`:
    have hrun : ∀ (N : FiniteInertialLaurentModel κ),
        N.IsNormalizedTime →
        1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → (N.d 2).order = 0 →
        1 ≤ (N.d 3).order → (N.d 4).order = 0 → 1 ≤ (N.d 5).order →
        (N.qP 3 - N.qP 2).coeff 0 = 0 → False := by
      intro N hnorm g0 g1 g2 g3 g4 g5 gwP0
      obtain ⟨_, _, _, hiff⟩ := N.limiting_circular_invariants
      dsimp only at hiff
      let P0 := fun i : Fin 4 => (N.qP i).coeff 0
      let M0 := fun i : Fin 4 => (N.qM i).coeff 0
      have gn2' := (hiff 2 (by omega)).not.mp (by omega)
      have gn4' := (hiff 4 (by omega)).not.mp (by omega)
      have gz1' := (hiff 1 (by omega)).mp g1
      have gz3' := (hiff 3 (by omega)).mp g3
      dsimp only [sqDistPair, Matrix.cons_val] at gn2' gn4' gz1' gz3'
      push Not at gn2' gn4'
      change (P0 3 - P0 0 ≠ 0) ∧ (M0 3 - M0 0 ≠ 0) at gn2'
      change (P0 3 - P0 1 ≠ 0) ∧ (M0 3 - M0 1 ≠ 0) at gn4'
      change P0 2 - P0 0 = 0 ∨ M0 2 - M0 0 = 0 at gz1'
      change P0 2 - P0 1 = 0 ∨ M0 2 - M0 1 = 0 at gz3'
      have hP32 : P0 3 - P0 2 = 0 := by rw [← HahnSeries.coeff_sub]; exact gwP0
      have hP20_ne : P0 2 - P0 0 ≠ 0 := fun h => gn2'.1 (by linear_combination hP32 + h)
      have hP21_ne : P0 2 - P0 1 ≠ 0 := fun h => gn4'.1 (by linear_combination hP32 + h)
      have hM20 : M0 2 - M0 0 = 0 := gz1'.resolve_left hP20_ne
      have hM21 : M0 2 - M0 1 = 0 := gz3'.resolve_left hP21_ne
      have hM10 : M0 1 - M0 0 = 0 := by linear_combination hM20 - hM21
      have hM32_ne : M0 3 - M0 2 ≠ 0 := fun h => gn2'.2 (by linear_combination h + hM20)
      have gvP0 : (N.qP 2 - N.qP 0).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hP20_ne
      have gv3P0 : (N.qP 2 - N.qP 1).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hP21_ne
      have gvM0 : (N.qM 2 - N.qM 0).coeff 0 = 0 := by rw [HahnSeries.coeff_sub]; exact hM20
      have guM0 : (N.qM 1 - N.qM 0).coeff 0 = 0 := by rw [HahnSeries.coeff_sub]; exact hM10
      have gwM0 : (N.qM 3 - N.qM 2).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hM32_ne
      by_cases guP0 : (N.qP 1 - N.qP 0).coeff 0 = 0
      · exact N.no_attached_triangle_true_pair hnorm g0 g1 g2 g3 g4 g5
          guP0 guM0 gvP0 gvM0 gwP0 gwM0
      · by_cases hunif : (N.d 0).order = (N.d 1).order ∧ (N.d 1).order = (N.d 3).order
        · have hs10 : (N.d 1).order = (N.d 0).order := hunif.1.symm
          have hs30 : (N.d 3).order = (N.d 0).order := hunif.2.symm.trans hs10
          rcases lt_trichotomy (N.d 5).order (N.d 0).order with h5_lt | h5_eq | h0_lt
          · by_cases hlow : 3 * (N.d 0).order < 2 * N.m_t
            · exact N.no_attached_triangle_uniform_low hnorm g0 g1 g2 g3 g4 g5
                hs10 hs30 guP0 gvP0 gv3P0 gwM0 (Or.inr ⟨h5_lt, hlow⟩)
            · exact N.no_attached_triangle_uniform_high hnorm g0 g1 g2 g3 g4 g5
                hs10 hs30 guP0 gvP0 gv3P0 gwM0 h5_lt (by omega)
          · exact N.no_attached_triangle_uniform_low hnorm g0 g1 g2 g3 g4 g5
              hs10 hs30 guP0 gvP0 gv3P0 gwM0 (Or.inl h5_eq)
          · refine N.no_unique_maximal_vanishing_edge g5 rfl fun e he => ?_
            fin_cases e
            · exact h0_lt
            · change (N.d 1).order < (N.d 5).order; rw [hs10]; exact h0_lt
            · change (N.d 2).order < (N.d 5).order; rw [g2]; omega
            · change (N.d 3).order < (N.d 5).order; rw [hs30]; exact h0_lt
            · change (N.d 4).order < (N.d 5).order; rw [g4]; omega
            · exact absurd rfl he
        · exact N.no_attached_triangle_distinct_unequal hnorm g0 g1 g2 g3 g4 g5
            guP0 gvP0 gv3P0 guM0 gvM0 gwP0 gwM0 hunif
    obtain ⟨_, _, _, hiff1⟩ := M1.limiting_circular_invariants
    dsimp only at hiff1
    have hz5' := (hiff1 5 (by omega)).mp hz5
    dsimp only [sqDistPair, Matrix.cons_val] at hz5'
    rw [← HahnSeries.coeff_sub, ← HahnSeries.coeff_sub] at hz5'
    rcases hz5' with hwP0 | hwM0
    · exact hrun M1 hnorm1 hz0 hz1 hn2 hz3 hn4 hz5 hwP0
    · exact hrun M1.chiralSwap hnorm1.chiralSwap hz0 hz1 hn2 hz3 hn4 hz5 hwM0
  · -- `4`-cycle `{1, 2, 3, 4}`:
    have hfin_p : ∀ e : Fin 6, 0 ≤ ((M.perm σ).d e).order := fun e => by
      rw [M.perm_d]; exact hfin _
    have hmask_c : ∀ e : Fin 6,
        decide (1 ≤ ((M.perm σ).d e).order) = decide (e ≠ 0 ∧ e ≠ 5) := hcyc
    have hz1 : 1 ≤ ((M.perm σ).d 1).order := of_decide_eq_true (by rw [hmask_c 1]; decide)
    have hz2 : 1 ≤ ((M.perm σ).d 2).order := of_decide_eq_true (by rw [hmask_c 2]; decide)
    have hz3 : 1 ≤ ((M.perm σ).d 3).order := of_decide_eq_true (by rw [hmask_c 3]; decide)
    have hz4 : 1 ≤ ((M.perm σ).d 4).order := of_decide_eq_true (by rw [hmask_c 4]; decide)
    have hn0 : ((M.perm σ).d 0).order = 0 := by
      have hnot : ¬(1 ≤ ((M.perm σ).d 0).order) := of_decide_eq_false (by rw [hmask_c 0]; decide)
      have := hfin_p 0; omega
    have hn5 : ((M.perm σ).d 5).order = 0 := by
      have hnot : ¬(1 ≤ ((M.perm σ).d 5).order) := of_decide_eq_false (by rw [hmask_c 5]; decide)
      have := hfin_p 5; omega
    exact (M.perm σ).no_canonical_four_cycle hn0 hz1 hz2 hz3 hz4 hn5

/-- **Master `≥ 3`-Zero Classification (`saari_equal_mass.tex` Section 7, `0 sorry`):**
Every finite-shape `FiniteInertialLaurentModel κ` with at least `3` vanishing distances has
`maskCount = 3` and reduces to either a `k = 1` Normalized True Triple (`M0.m_t = 3`) or a
`k = 1` Normalized Order-`1/2` Nontrue Triangle (`M0.m_t = 2`). -/
theorem three_or_more_zeros_classification [IsAlgClosed κ]
    (M : FiniteInertialLaurentModel κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (M.d e).order)
    (hmc_ge3 : 3 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order))) :
    (∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      (M0.L0 = M.L0 ∨ M0.L0 = -M.L0) ∧
      M0.m_t = 3 ∧
      (M0.d 0).order = 2 ∧ (M0.d 1).order = 2 ∧ (M0.d 3).order = 2 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).order = 2 ∧ (M0.qP 2 - M0.qP 0).order = 2 ∧
      (M0.qP 2 - M0.qP 1).order = 2 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧ (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2 ∧
      ((M0.r 0).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 1).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 3).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      (M0.r 0).coeff (-2) + (M0.r 1).coeff (-2) + (M0.r 3).coeff (-2) = 0) ∨
    (∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      (M0.L0 = M.L0 ∨ M0.L0 = -M.L0) ∧
      M0.m_t = 2 ∧
      (M0.d 0).order = 1 ∧ (M0.d 1).order = 1 ∧ (M0.d 3).order = 1 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 1).coeff 0 ≠ 0 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2) := by
  let mask : Fin 6 → Bool := fun e => decide (1 ≤ (M.d e).order)
  have hle6 : maskCount mask ≤ 6 := maskCount_le_six mask
  have hne6 : maskCount mask ≠ 6 := fun h6 => by
    have hall : ∀ e : Fin 6, mask e = true := by
      have hcard : (Finset.univ.filter fun e : Fin 6 => mask e = true).card =
          (Finset.univ : Finset (Fin 6)).card := by simpa [maskCount] using h6
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
      intro e
      have hmem : e ∈ Finset.univ.filter (fun e' : Fin 6 => mask e' = true) := by
        rw [heq]; exact Finset.mem_univ e
      exact (Finset.mem_filter.mp hmem).2
    exact M.no_six_zeros fun e => of_decide_eq_true (hall e)
  have hne5 : maskCount mask ≠ 5 := fun h5 => M.no_five_zeros hfin h5
  have hne4 : maskCount mask ≠ 4 := fun h4 => M.no_four_zeros hfin h4
  have hmc3 : maskCount mask = 3 := by dsimp only [mask] at hmc_ge3 hle6 hne6 hne5 hne4 ⊢; omega
  exact M.three_zeros_true_triple_or_half_nontrue_triangle hfin hmc3

end FourZerosPartIIHigh

end FiniteInertialLaurentModel

end Saari.EqualMass
