import SaariVerification.FiniteTriangleCenteredReduction
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 6900000 in
/-- A normalized proportional true-triple column is the centered
cube-root column, with signs fixed by the cyclic differences. -/
theorem normalized_true_triple_root_column {K : Type*} [Field K] [CharZero K]
    (β x : Fin 3 → K) (hβ₀ : β 0 = 1) (hCube : ∀ i, β i ^ 3 = 1)
    (hPot : ∑ i, (β i)⁻¹ = 0) (hCenter : ∑ i, x i = 0)
    (hSquare : ∀ i, β i ^ 2 = triangleEdgeProduct x x i) (hDiff : x 1 - x 0 = 1) :
    let w := β 1
    w ^ 2 + w + 1 = 0 ∧ β 2 = w ^ 2 ∧
      ∀ i, x i = (![1, w, w ^ 2] : Fin 3 → K) i / (w - 1) := by
  intro w
  have hβ (i : Fin 3) : β i ≠ 0 := by
    intro h
    have hc := hCube i
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
    exact zero_ne_one hc
  have hRec (i : Fin 3) : (β i)⁻¹ = β i ^ 2 := by
    symm
    rw [← one_div]
    apply (eq_div_iff (hβ i)).2
    rw [← pow_succ, hCube]
  have hSqSum : 1 + β 1 ^ 2 + β 2 ^ 2 = 0 := by
    simpa only [Fin.sum_univ_three, hRec, hβ₀, one_pow] using hPot
  have hN₁ : β 1 ≠ 1 := by
    intro h
    have h₂ : β 2 ^ 2 = -2 := by
      rw [h, one_pow] at hSqSum
      linear_combination hSqSum
    have hc := congrArg (fun r : K => r ^ 3) h₂
    change (β 2 ^ 2) ^ 3 = (-2 : K) ^ 3 at hc
    rw [← pow_mul, show (2 * 3 : ℕ) = 3 * 2 by decide, pow_mul, hCube 2, one_pow] at hc
    norm_num at hc
  have hN₂ : β 2 ≠ 1 := by
    intro h
    have h₁ : β 1 ^ 2 = -2 := by
      rw [h, one_pow] at hSqSum
      linear_combination hSqSum
    have hc := congrArg (fun r : K => r ^ 3) h₁
    change (β 1 ^ 2) ^ 3 = (-2 : K) ^ 3 at hc
    rw [← pow_mul, show (2 * 3 : ℕ) = 3 * 2 by decide, pow_mul, hCube 1, one_pow] at hc
    norm_num at hc
  have hW (i : Fin 3) (hi : β i ≠ 1) : β i ^ 2 + β i + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hi)
    linear_combination hCube i
  have hOne := hW 1 hN₁
  have hTwo := hW 2 hN₂
  have hSum : 1 + β 1 + β 2 = 0 := by linear_combination hOne + hTwo - hSqSum
  have hB₂ : β 2 = w ^ 2 := by
    change β 2 = β 1 ^ 2
    linear_combination hSum - hOne
  have h₁ : (x 2 - x 1) ^ 2 = β 1 ^ 2 := by
    have h := hSquare 1
    change β 1 ^ 2 = (x 2 - x 1) * (x 2 - x 1) at h
    rw [pow_two]
    exact h.symm
  have h₂ : (x 0 - x 2) ^ 2 = β 2 ^ 2 := by
    have h := hSquare 2
    change β 2 ^ 2 = (x 0 - x 2) * (x 0 - x 2) at h
    rw [pow_two]
    exact h.symm
  have hSign (p q : K) (h : p ^ 2 = q ^ 2) : p = q ∨ p = -q := by
    have he : (p - q) * (p + q) = 0 := by linear_combination h
    rcases mul_eq_zero.mp he with hp | hp
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
  have hD₁ : x 2 - x 1 = β 1 := by
    rcases hSign _ _ h₁ with h | h
    · exact h
    · rcases hSign _ _ h₂ with h' | h'
      · have he : 2 * β 1 = 0 := by linear_combination h + h' + hDiff + hSum
        exact (mul_ne_zero two_ne_zero (hβ 1) he).elim
      · have he : (2 : K) = 0 := by linear_combination hSum - h - h' - hDiff
        exact (two_ne_zero he).elim
  have hD₂ : x 0 - x 2 = β 2 := by linear_combination -hDiff - hD₁ - hSum
  let z (i : Fin 3) := (![1, w, w ^ 2] : Fin 3 → K) i / (w - 1)
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hN₁
  have hz : ∑ i, z i = 0 := by
    rw [Fin.sum_univ_three]
    change 1 / (w - 1) + w / (w - 1) + w ^ 2 / (w - 1) = 0
    rw [← add_div, ← add_div]
    have h : 1 + w + w ^ 2 = 0 := by
      dsimp only [w]
      linear_combination hOne
    rw [h, zero_div]
  have hz₀ : z 1 - z 0 = 1 := by
    change w / (w - 1) - 1 / (w - 1) = 1
    rw [← sub_div, div_self hw]
  have hz₁ : z 2 - z 1 = w := by
    change w ^ 2 / (w - 1) - w / (w - 1) = w
    rw [← sub_div]
    apply (div_eq_iff hw).2
    ring
  rw [Fin.sum_univ_three] at hCenter hz
  refine ⟨hOne, hB₂, fun i => ?_⟩
  change x i = z i
  change x 2 - x 1 = w at hD₁
  fin_cases i
  · change x 0 = z 0
    linear_combination (hCenter - hz - 2 * (hDiff - hz₀) - (hD₁ - hz₁)) / 3
  · change x 1 = z 1
    linear_combination (hCenter - hz + hDiff - hz₀ - (hD₁ - hz₁)) / 3
  · change x 2 = z 2
    linear_combination (hCenter - hz + hDiff - hz₀ + 2 * (hD₁ - hz₁)) / 3

end SaariVerification
