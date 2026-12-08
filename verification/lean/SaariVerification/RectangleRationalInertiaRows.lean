import SaariVerification.RectangleFifthInertia

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option maxHeartbeats 1900000 in
/-- The second, fourth and fifth rectangle identities in the normalized
rational half-side coordinates used by the certificates. -/
theorem rationalRectangle_inertia_rows (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C P Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let u := (t : ℂ)
    let a := 1 - u ^ 2
    let b := 2 * u
    let h := (2 * a)⁻¹
    let k := (2 * b)⁻¹
    let g := (2 * (1 + u ^ 2))⁻¹
    (b ^ 2 * B ^ 2 + a ^ 2 * C ^ 2 + P ^ 2 + Q ^ 2 = (h + k + g) / 2) ∧
    (b ^ 2 * (12 * g ^ 5 * a ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 + 24 * g ^ 5 * a ^ 2 * b ^ 2 * B * C +
      a ^ 2 * (12 * g ^ 5 * b ^ 2 - g ^ 3 - h ^ 3) * C ^ 2 + (2 * h ^ 3 - k ^ 3) * P ^ 2 + (2 * k ^ 3 - h ^ 3) * Q ^ 2 =
      -2 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2)) ∧
    P * Q * (B * k ^ 3 + C * h ^ 3) = 0 := by
  intro u a b h k g
  let a₀ : ℝ := 1 - t ^ 2
  let b₀ : ℝ := 2 * t
  have ha₀ : 0 < a₀ := by
    have he : 0 < (1 - t) * (1 + t) := mul_pos (sub_pos.mpr ht₁) (by positivity)
    dsimp only [a₀]
    nlinarith only [he]
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have ha : (a₀ : ℂ) = a := by simp [a₀, a, u]
  have hb : (b₀ : ℂ) = b := by simp [b₀, b, u]
  have hd : (Real.sqrt (a₀ ^ 2 + b₀ ^ 2) : ℂ) = 1 + u ^ 2 := by
    have hd₀ : Real.sqrt (a₀ ^ 2 + b₀ ^ 2) = 1 + t ^ 2 := by
      rw [show a₀ ^ 2 + b₀ ^ 2 = (1 + t ^ 2) ^ 2 by dsimp [a₀, b₀]; ring, Real.sqrt_sq (by positivity)]
    rw [hd₀]
    simp [u]
  obtain ⟨h₂, h₄, h₅⟩ := rectangle_inertia_two_four_five a₀ b₀ ha₀ hb₀ (![B, C, P, Q])
  have hTest (n : ℕ) (hn : 0 < n) (hn₇ : n ≤ 7) : MvPolynomial.eval (![B, C, P, Q] : Fin 4 → ℂ)
      (rectangleInertiaPolynomial a b (1 + u ^ 2) n) = 0 := hTests n hn hn₇
  simp only [ha, hb, hd, hTest 2 (by decide) (by decide), hTest 4 (by decide) (by decide), hTest 5 (by decide) (by decide),
    mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at h₂ h₄ h₅
  have hSide (z : ℂ) (hz : z ≠ 0) : z ^ 2 * ((2 * z)⁻¹) ^ 2 = 1 / 4 := by
    rw [← mul_pow, mul_inv, ← mul_assoc, mul_comm z (2 : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    norm_num
  have ha' : a ≠ 0 := ha ▸ Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hb' : b ≠ 0 := hb ▸ Complex.ofReal_ne_zero.mpr hb₀.ne'
  have hR₁ : 12 * h ^ 5 * a ^ 2 = 3 * h ^ 3 := by linear_combination 12 * h ^ 3 * hSide a ha'
  have hR₂ : 12 * k ^ 5 * b ^ 2 = 3 * k ^ 3 := by linear_combination 12 * k ^ 3 * hSide b hb'
  change 0 = 16 * b ^ 2 * (12 * g ^ 5 * a ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 +
    384 * g ^ 5 * a ^ 2 * b ^ 2 * B * C + 16 * a ^ 2 * (12 * g ^ 5 * b ^ 2 - g ^ 3 - h ^ 3) * C ^ 2 +
    16 * (12 * h ^ 5 * a ^ 2 - h ^ 3 - k ^ 3) * P ^ 2 + 16 * (12 * k ^ 5 * b ^ 2 - h ^ 3 - k ^ 3) * Q ^ 2 +
    32 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2) at h₄
  rw [hR₁, hR₂] at h₄
  refine ⟨?_, ?_, ?_⟩
  · change 0 = 8 * (b ^ 2 * B ^ 2 + a ^ 2 * C ^ 2 + P ^ 2 + Q ^ 2) - 4 * (h + k + g) at h₂
    linear_combination -(1 / 8 : ℂ) * h₂
  · linear_combination -(1 / 16 : ℂ) * h₄
  · change 0 = 288 * P * Q * (B * k ^ 3 + C * h ^ 3) at h₅
    linear_combination -(1 / 288 : ℂ) * h₅

theorem rectangle_mixed_ratio_of_linear_constraint (a b B C : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : B * ((2 * b)⁻¹) ^ 3 + C * ((2 * a)⁻¹) ^ 3 = 0) : C = (-a ^ 3 / b ^ 3) * B := by
  have hSide (x : ℂ) (hx : x ≠ 0) : x ^ 3 * ((2 * x)⁻¹) ^ 3 = 1 / 8 := by
    rw [← mul_pow, mul_inv, ← mul_assoc, mul_comm x (2 : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    norm_num
  have hClear : B * a ^ 3 + C * b ^ 3 = 0 := by
    linear_combination 8 * a ^ 3 * b ^ 3 * h - 8 * B * a ^ 3 * hSide b hb - 8 * C * b ^ 3 * hSide a ha
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (pow_ne_zero 3 hb)).mpr (by linear_combination hClear)

end

end SaariVerification.NewtonianTrajectory
