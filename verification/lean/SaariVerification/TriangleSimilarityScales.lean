import Mathlib.Tactic

namespace SaariVerification

noncomputable section

/-- For a time-order-two triangle, the Newtonian similarity, the
parameter rescaling, and the circular scaling normalize the first
signed length, the time multiplier, and the first plus difference. -/
theorem exists_triangle_similarity_scales {K : Type*} [Field K] [CharZero K]
    (a β d : K) (ha : a ≠ 0) (hβ : β ≠ 0) (hd : d ≠ 0) :
    ∃ h c p : Kˣ, let b := (h : K) ^ 2
      b * (c : K) * β = 1 ∧ (p : K) * d = 1 ∧
      (((h : K) ^ 3)⁻¹ * (a * (c : K) ^ (-(2 : ℤ)))) = (1 / 2 : K) := by
  let h : Kˣ := (Units.mk0 (2 * a * β ^ 2)
    (mul_ne_zero (mul_ne_zero two_ne_zero ha) (pow_ne_zero _ hβ)))⁻¹
  let c : Kˣ := (h ^ 2 * Units.mk0 β hβ)⁻¹
  let p : Kˣ := (Units.mk0 d hd)⁻¹
  have hh : (h : K) = (2 * a * β ^ 2)⁻¹ := rfl
  have hc : (c : K) = ((h : K) ^ 2 * β)⁻¹ := by
    simp only [c, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
  have hp : (p : K) = d⁻¹ := rfl
  have hH : (h : K) ≠ 0 := h.ne_zero
  refine ⟨h, c, p, ?_, ?_, ?_⟩
  · rw [hc]
    field_simp [hH, hβ]
  · rw [hp, inv_mul_cancel₀ hd]
  · rw [zpow_neg, zpow_ofNat, hc]
    simp only [inv_pow, inv_inv]
    have hScale : (((h : K) ^ 3)⁻¹ * (a * ((h : K) ^ 2 * β) ^ 2)) = (h : K) * a * β ^ 2 := by
      field_simp [hH]
      ring
    rw [hScale, hh]
    field_simp [ha, hβ] <;> ring

end

end SaariVerification
