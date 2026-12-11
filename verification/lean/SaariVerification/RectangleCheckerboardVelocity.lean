import SaariVerification.RectangleFifthInertia

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option maxHeartbeats 2300000 in
/-- When both linear modes vanish, the second and fourth inertia
tests determine the two remaining squared modes at every nonsquare
rectangle. The determinant is `384 * (k³ - h³)`. -/
theorem rectangle_checkerboard_squares (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (P Q : ℂ) (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n) = 0) :
    let h := (2 * (a : ℂ))⁻¹
    let k := (2 * (b : ℂ))⁻¹
    let g := (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹
    let S := (h + k + g) / 2
    let E := (a : ℂ) ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + (b : ℂ) ^ 2 * (k ^ 3 + g ^ 3) ^ 2
    P ^ 2 = (2 * E + (2 * k ^ 3 - h ^ 3) * S) / (3 * (k ^ 3 - h ^ 3)) ∧
    Q ^ 2 = (-2 * E - (2 * h ^ 3 - k ^ 3) * S) / (3 * (k ^ 3 - h ^ 3)) := by
  intro h k g S E
  let m : Fin 4 → ℂ := ![0, 0, P, Q]
  have hB : m 0 = 0 := rfl
  have hC : m 1 = 0 := rfl
  have hP : m 2 = P := rfl
  have hQ : m 3 = Q := rfl
  obtain ⟨h₂, h₄, _⟩ := rectangle_inertia_two_four_five a b ha hb m
  dsimp only at h₂ h₄
  rw [hTests 2 (Or.inl rfl), mul_zero, hB, hC, hP, hQ] at h₂
  rw [hTests 4 (Or.inr rfl), mul_zero, hB, hC, hP, hQ] at h₄
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, zero_mul, add_zero] at h₂ h₄
  have hRad (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ 2 * ((2 * (x : ℂ))⁻¹) ^ 2 = 1 / 4 := by
    have h₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring
  have hN (x r : ℂ) (hr : x ^ 2 * r ^ 2 = 1 / 4) : 12 * r ^ 5 * x ^ 2 = 3 * r ^ 3 := by
    linear_combination 12 * r ^ 3 * hr
  rw [hN _ _ (hRad a ha), hN _ _ (hRad b hb)] at h₄
  have hEnergy : P ^ 2 + Q ^ 2 = S := by
    dsimp only [S]
    linear_combination -(1 / 8 : ℂ) * h₂
  have hFourth : (2 * h ^ 3 - k ^ 3) * P ^ 2 + (2 * k ^ 3 - h ^ 3) * Q ^ 2 = -2 * E := by
    dsimp only [E]
    linear_combination -(1 / 16 : ℂ) * h₄
  have hDistinct : k ^ 3 ≠ h ^ 3 := by
    intro he
    dsimp only [k, h] at he
    have hr : ((2 * b)⁻¹) ^ 3 = ((2 * a)⁻¹) ^ 3 := by exact_mod_cast he
    have hi := (Odd.pow_injective (R := ℝ) (n := 3) (by decide)) hr
    exact hab (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (inv_injective hi.symm))
  have hDet : 3 * (k ^ 3 - h ^ 3) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hDistinct)
  constructor
  · apply (eq_div_iff hDet).mpr
    linear_combination (2 * k ^ 3 - h ^ 3) * hEnergy - hFourth
  · apply (eq_div_iff hDet).mpr
    linear_combination hFourth - (2 * h ^ 3 - k ^ 3) * hEnergy

end

end SaariVerification.NewtonianTrajectory
