import Mathlib.Tactic.LinearCombination

namespace SaariVerification

variable {K : Type*} [Field K] [CharZero K]

/-- The signed reciprocal sum is incompatible with the weight ratios
required by an attached triangle whose incident vertex is its center. -/
theorem closed_attached_incident_center_weights_false
    (p q r : K) (hr : r ≠ 0) (hSum : p + q + r = 0)
    (h₀ : p ^ 3 = -2 * r ^ 3) (h₁ : q ^ 3 = -2 * r ^ 3) : False := by
  by_cases hEq : p = q
  · have hR : r = -2 * p := by rw [← hEq] at hSum; linear_combination hSum
    have hp : p ^ 3 = 0 := by
      rw [hR] at h₀
      linear_combination -(1 / 15 : K) * h₀
    apply pow_ne_zero 3 hr
    rw [hR, mul_pow, hp, mul_zero]
  have hQuad : p ^ 2 + p * q + q ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (p - q) * (p ^ 2 + p * q + q ^ 2) = 0 by
      linear_combination h₀ - h₁)).resolve_left (sub_ne_zero.mpr hEq)
  have hR : r = -(p + q) := by linear_combination hSum
  have hCube : r ^ 3 = p ^ 3 := by
    rw [hR]
    linear_combination -(2 * p + q) * hQuad
  apply pow_ne_zero 3 hr
  linear_combination (1 / 3 : K) * hCube + (1 / 3 : K) * h₀

/-- Pair the canceling small force with the centered large column.
Symmetry removes the internal force, leaving the attachment force. -/
theorem closed_attached_supercritical_leading_false
    (p q r x₀ x₁ y₀ y₁ c : K) (hr : r ≠ 0) (hx₀ : x₀ ≠ 0) (hc : c ≠ 0)
    (hSum : p + q + r = 0)
    (hX₀ : -2 * x₀ * p ^ 3 - x₁ * q ^ 3 + (x₁ - x₀) * r ^ 3 = 0)
    (hX₁ : -x₀ * p ^ 3 - 2 * x₁ * q ^ 3 + (x₀ - x₁) * r ^ 3 = 0)
    (hY₀ : -2 * y₀ * p ^ 3 - y₁ * q ^ 3 + (y₁ - y₀) * r ^ 3 = c)
    (hY₁ : -y₀ * p ^ 3 - 2 * y₁ * q ^ 3 + (y₀ - y₁) * r ^ 3 = c) : False := by
  have hPair : (x₀ + x₁) * c = 0 := by
    linear_combination (2 * y₀ - y₁) * hX₀ + (2 * y₁ - y₀) * hX₁ -
      (2 * x₀ - x₁) * hY₀ - (2 * x₁ - x₀) * hY₁
  have hXsum := (mul_eq_zero.mp hPair).resolve_right hc
  have hX : x₁ = -x₀ := eq_neg_of_add_eq_zero_right hXsum
  rw [hX] at hX₀ hX₁
  have hp : p ^ 3 = -2 * r ^ 3 := by
    apply mul_left_cancel₀ hx₀
    linear_combination -(2 / 3 : K) * hX₀ + (1 / 3 : K) * hX₁
  have hq : q ^ 3 = -2 * r ^ 3 := by
    apply mul_left_cancel₀ hx₀
    linear_combination -(1 / 3 : K) * hX₀ + (2 / 3 : K) * hX₁
  exact closed_attached_incident_center_weights_false p q r hr hSum hp hq

end SaariVerification
