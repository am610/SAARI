import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

namespace SaariVerification

open scoped BigOperators

private theorem infinity_star_centered_of_constant_inner {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hI : ∑ i, x i * y i = 0)
    (hOutside : ∀ i : Fin 3, (x 0 - x i.succ) * (y 0 - y i.succ) ≠ 0)
    (h : ∀ i : Fin 3, y i.succ = y 1) :
    ∃ w : K, w ≠ 0 ∧ x 0 = 0 ∧ y 0 = -3 * w ∧
      (∀ i : Fin 3, y i.succ = w ∧ x i.succ ≠ 0) := by
  let w := y 1
  have hInner (i : Fin 3) : y i.succ = w := h i
  have hY₀ : y 0 = -3 * w := by
    rw [Fin.sum_univ_succ] at hy
    simp only [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hy
    linear_combination hy
  have hW : w ≠ 0 := by
    intro hW
    have h₀ := right_ne_zero_of_mul (hOutside 0)
    rw [hY₀, hInner, hW, mul_zero, sub_self] at h₀
    exact h₀ rfl
  have hI' : x 0 * y 0 + (∑ i : Fin 3, x i.succ * y i.succ) = 0 := by
    simpa only [Fin.sum_univ_succ] using hI
  rw [Fin.sum_univ_succ] at hx
  simp only [hInner, ← Finset.sum_mul] at hI'
  have hX₀ : x 0 = 0 := by
    rw [hY₀] at hI'
    have he : (4 * w) * x 0 = 0 := by linear_combination w * hx - hI'
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hW)
  refine ⟨w, hW, hX₀, hY₀, fun i => ⟨hInner i, ?_⟩⟩
  have he := left_ne_zero_of_mul (hOutside i)
  rw [hX₀, zero_sub, neg_ne_zero] at he
  exact he

set_option maxHeartbeats 6000000 in
/-- On a leading star of poles, the inner triangle shares one circular
coordinate. The outer body has zero coordinate in the other column. -/
theorem infinity_star_leading_circular_columns {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hI : ∑ i, x i * y i = 0)
    (hOutside : ∀ i : Fin 3, (x 0 - x i.succ) * (y 0 - y i.succ) ≠ 0)
    (hZero : ∀ i j : Fin 3, (x i.succ - x j.succ) * (y i.succ - y j.succ) = 0) :
    (∃ w : K, w ≠ 0 ∧ x 0 = 0 ∧ y 0 = -3 * w ∧
      (∀ i : Fin 3, y i.succ = w ∧ x i.succ ≠ 0)) ∨
    (∃ w : K, w ≠ 0 ∧ y 0 = 0 ∧ x 0 = -3 * w ∧
      (∀ i : Fin 3, x i.succ = w ∧ y i.succ ≠ 0)) := by
  by_cases h : ∀ i : Fin 3, x i.succ = x 1
  · right
    exact infinity_star_centered_of_constant_inner y x hy hx
      (by simpa only [mul_comm] using hI) (fun i => by simpa only [mul_comm] using hOutside i) h
  · left
    push_neg at h
    obtain ⟨i, hi⟩ := h
    have hY : y i.succ = y 1 := by
      have he : (x i.succ - x 1) * (y i.succ - y 1) = 0 := hZero i 0
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi))
    apply infinity_star_centered_of_constant_inner x y hx hy hI hOutside
    intro j
    by_cases hji : x j.succ = x 1
    · have he : x j.succ ≠ x i.succ := hji ▸ Ne.symm hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (hZero j i)).resolve_left (sub_ne_zero.mpr he))).trans hY
    · have he : (x j.succ - x 1) * (y j.succ - y 1) = 0 := hZero j 0
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hji))

/-- The two leading star columns are linearly independent. -/
theorem infinity_star_leading_columns_independent {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (w : K) (hw : w ≠ 0) (hx : x 0 = 0) (hy : y 0 = -3 * w)
    (hInner : x 1 ≠ 0) (a b : K) (h : ∀ i, a * x i + b * y i = 0) : a = 0 ∧ b = 0 := by
  have ht := h 0
  rw [hx, hy, mul_zero, zero_add] at ht
  have hb : b = 0 := (mul_eq_zero.mp ht).resolve_right (mul_ne_zero (by norm_num) hw)
  have h₁ := h 1
  rw [hb, zero_mul, add_zero] at h₁
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hInner, hb⟩

end SaariVerification
