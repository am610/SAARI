import SaariVerification.FiniteClosedAttachedLeadingForce
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

private theorem three_fourth_powers_sum_zero_false (p q r : K)
    (hp : p ≠ 0) (hr : r ≠ 0) (hSum : p + q + r = 0)
    (h₁ : p ^ 4 = q ^ 4) (h₂ : p ^ 4 = r ^ 4) : False := by
  have hProd : (p ^ 2 - q ^ 2) * (p ^ 2 + q ^ 2) = 0 := by linear_combination h₁
  rcases mul_eq_zero.mp hProd with hEq | hOpp
  · have hPQ : (p - q) * (p + q) = 0 := by linear_combination hEq
    rcases mul_eq_zero.mp hPQ with hP | hQ
    · have hpq := sub_eq_zero.mp hP
      have hR : r = -2 * p := by rw [← hpq] at hSum; linear_combination hSum
      rw [hR] at h₂
      exact pow_ne_zero 4 hp (by linear_combination -(1 / 15 : K) * h₂)
    · rw [hQ, zero_add] at hSum
      exact hr hSum
  · have hR : r ^ 2 = 2 * p * q := by
      have h : r = -(p + q) := by linear_combination hSum
      rw [h]
      linear_combination hOpp
    have hZ : p ^ 4 = 0 := by
      linear_combination (1 / 5 : K) * h₂ + (r ^ 2 + 2 * p * q) / 5 * hR +
        (4 / 5 : K) * p ^ 2 * hOpp
    exact pow_ne_zero 4 hp hZ

set_option maxRecDepth 4000 in
set_option maxHeartbeats 13000000 in
/-- When the attachment contributes at a later degree, the leading
large and small triangle balances cannot coexist. This includes a
zero small multiplier and a nonzero one at the critical time order. -/
theorem closed_attached_unforced_leading_false
    (b₀ b₁ b₂ x₀ x₁ y₀ y₁ ell : K)
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hx₀ : x₀ ≠ 0)
    (hPot : b₀⁻¹ + b₁⁻¹ + b₂⁻¹ = 0)
    (hS₀ : x₀ * y₀ = b₀ ^ 2) (hS₁ : x₁ * y₁ = b₁ ^ 2)
    (hS₂ : (x₁ - x₀) * (y₁ - y₀) = b₂ ^ 2)
    (hX₀ : attachedTriangleInnerForce x₀ x₁ (b₀⁻¹ ^ 3) (b₁⁻¹ ^ 3) (b₂⁻¹ ^ 3) = 0)
    (hX₁ : attachedTriangleInnerForce x₁ x₀ (b₁⁻¹ ^ 3) (b₀⁻¹ ^ 3) (b₂⁻¹ ^ 3) = 0)
    (hY₀ : attachedTriangleInnerForce y₀ y₁ (b₀⁻¹ ^ 3) (b₁⁻¹ ^ 3) (b₂⁻¹ ^ 3) = ell * y₀)
    (hY₁ : attachedTriangleInnerForce y₁ y₀ (b₁⁻¹ ^ 3) (b₀⁻¹ ^ 3) (b₂⁻¹ ^ 3) = ell * y₁) : False := by
  unfold attachedTriangleInnerForce at hX₀ hX₁ hY₀ hY₁
  rcases eq_or_ne ell 0 with hEll | hEll
  · rw [hEll, zero_mul] at hY₀ hY₁
    have hXP : x₀ * b₀⁻¹ ^ 3 = -(x₁ * b₁⁻¹ ^ 3) := by
      linear_combination -(1 / 3 : K) * hX₀ - (1 / 3 : K) * hX₁
    have hYP : y₀ * b₀⁻¹ ^ 3 = -(y₁ * b₁⁻¹ ^ 3) := by
      linear_combination -(1 / 3 : K) * hY₀ - (1 / 3 : K) * hY₁
    have hXR : (x₁ - x₀) * b₂⁻¹ ^ 3 = x₀ * b₀⁻¹ ^ 3 := by
      linear_combination (2 / 3 : K) * hX₀ - (1 / 3 : K) * hX₁
    have hYR : (y₁ - y₀) * b₂⁻¹ ^ 3 = y₀ * b₀⁻¹ ^ 3 := by
      linear_combination (2 / 3 : K) * hY₀ - (1 / 3 : K) * hY₁
    have hPower (b : K) (hb : b ≠ 0) : b ^ 2 * b⁻¹ ^ 6 = b⁻¹ ^ 4 := by
      field_simp [hb] <;> ring
    have hP : b₀⁻¹ ^ 4 = b₁⁻¹ ^ 4 := by
      calc
        _ = (x₀ * b₀⁻¹ ^ 3) * (y₀ * b₀⁻¹ ^ 3) := by rw [← hPower b₀ hb₀, ← hS₀]; ring
        _ = (x₁ * b₁⁻¹ ^ 3) * (y₁ * b₁⁻¹ ^ 3) := by rw [hXP, hYP, neg_mul_neg]
        _ = _ := by rw [← hPower b₁ hb₁, ← hS₁]; ring
    have hR : b₀⁻¹ ^ 4 = b₂⁻¹ ^ 4 := by
      calc
        _ = (x₀ * b₀⁻¹ ^ 3) * (y₀ * b₀⁻¹ ^ 3) := by rw [← hPower b₀ hb₀, ← hS₀]; ring
        _ = ((x₁ - x₀) * b₂⁻¹ ^ 3) * ((y₁ - y₀) * b₂⁻¹ ^ 3) := by rw [hXR, hYR]
        _ = _ := by rw [← hPower b₂ hb₂, ← hS₂]; ring
    exact three_fourth_powers_sum_zero_false _ _ _ (inv_ne_zero hb₀) (inv_ne_zero hb₂) hPot hP hR
  have hDot : ell * ((2 * x₀ - x₁) * y₀ + (2 * x₁ - x₀) * y₁) = 0 := by
    linear_combination (2 * y₀ - y₁) * hX₀ + (2 * y₁ - y₀) * hX₁ -
      (2 * x₀ - x₁) * hY₀ - (2 * x₁ - x₀) * hY₁
  have hS : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 0 := by
    have he := (mul_eq_zero.mp hDot).resolve_left hEll
    rw [← hS₀, ← hS₁, ← hS₂]
    linear_combination he
  let β : Fin 3 → K := ![b₀, b₁, b₂]
  have hβ (i : Fin 3) : β i ≠ 0 := by
    fin_cases i
    · exact hb₀
    · exact hb₁
    · exact hb₂
  have hCube := triangle_signed_lengths_cubes_eq β hβ
    (by rw [Fin.sum_univ_three]; exact hPot) (by rw [Fin.sum_univ_three]; exact hS)
  have he₁ : b₁ ^ 3 = b₀ ^ 3 := (hCube 1).trans (hCube 0).symm
  have he₂ : b₂ ^ 3 = b₀ ^ 3 := (hCube 2).trans (hCube 0).symm
  simp only [inv_pow, he₁, he₂] at hX₀
  have hZ : (3 : K) * x₀ * (b₀ ^ 3)⁻¹ = 0 := by linear_combination -hX₀
  exact mul_ne_zero (mul_ne_zero (by norm_num) hx₀) (inv_ne_zero (pow_ne_zero 3 hb₀)) hZ

end SaariVerification
