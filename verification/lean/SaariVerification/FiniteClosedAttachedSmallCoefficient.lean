import SaariVerification.FiniteClosedAttachedSmallJets

namespace SaariVerification

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- With the first attachment force canceled, its next weight is nonzero
because the two small leading separations differ. -/
theorem closed_attached_small_second_weight_ne_zero
    (x₀ x₁ y₀ y₁ β₀ β₁ : K) (h₀ : β₀ ≠ 0) (h₁ : β₁ ≠ 0)
    (hs₀ : x₀ * y₀ = β₀ ^ 2) (hs₁ : x₁ * y₁ = β₁ ^ 2) (hy : y₀ ≠ y₁)
    (hFirst : x₀ * β₀⁻¹ ^ 3 + x₁ * β₁⁻¹ ^ 3 = 0) :
    x₀ ^ 2 * β₀⁻¹ ^ 5 + x₁ ^ 2 * β₁⁻¹ ^ 5 ≠ 0 := by
  have hy₀ : y₀ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs₀
    exact pow_ne_zero 2 h₀ hs₀.symm
  have hy₁ : y₁ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs₁
    exact pow_ne_zero 2 h₁ hs₁.symm
  have hx₀ : x₀ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs₀
    exact pow_ne_zero 2 h₀ hs₀.symm
  have hW (x y β : K) (hβ : β ≠ 0) (hy : y ≠ 0) (hs : x * y = β ^ 2) :
      x ^ 2 * β⁻¹ ^ 5 = x * β⁻¹ ^ 3 / y := by
    field_simp [hβ, hy]
    linear_combination x * β ^ 3 * hs
  rw [hW _ _ _ h₀ hy₀ hs₀, hW _ _ _ h₁ hy₁ hs₁,
    eq_neg_of_add_eq_zero_right hFirst, div_eq_mul_inv, div_eq_mul_inv, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  exact mul_ne_zero (mul_ne_zero hx₀ (pow_ne_zero 3 (inv_ne_zero h₀)))
    (sub_ne_zero.mpr (inv_injective.ne hy))

set_option maxHeartbeats 5700000 in
/-- At the forced attachment order, the two Newtonian balances make
the first uncanceled potential coefficient seventeen elevenths of
the leading attachment reciprocal. -/
theorem closed_attached_small_potential_coefficient
    (s d : ℤ) (hOrder : 5 * d = 3 * s)
    (a γ C x y β : K) (hβ : β ≠ 0) (hSquare : x * y = β ^ 2) :
    let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - ((2 * s : ℤ) : K))
    A (4 * s - 3 * d) * γ = -(y * β⁻¹ ^ 3) →
    A (2 * d) * x = (3 / 2 : K) * γ * C →
    β⁻¹ + (3 / 8 : K) * γ ^ 2 * C = (17 / 11 : K) * β⁻¹ := by
  intro A hY hX
  have hdK : (5 : K) * (d : K) = 3 * (s : K) := by exact_mod_cast hOrder
  have hd' : (d : K) = (3 / 5 : K) * (s : K) := by linear_combination (1 / 5 : K) * hdK
  have hA₀ : A (4 * s - 3 * d) = (11 / 25 : K) * a ^ 2 * (s : K) ^ 2 := by
    simp only [A, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hd']
    ring
  have hA₁ : A (2 * d) = -(24 / 25 : K) * a ^ 2 * (s : K) ^ 2 := by
    simp only [A, Int.cast_mul, Int.cast_ofNat, hd']
    ring
  have hRec : x * (y * β⁻¹ ^ 3) = β⁻¹ := by
    rw [← mul_assoc, hSquare]
    field_simp [hβ] <;> ring
  have hCommon : a ^ 2 * (s : K) ^ 2 * x * γ = -(25 / 11 : K) * β⁻¹ := by
    rw [hA₀] at hY
    linear_combination (25 / 11 : K) * x * hY - (25 / 11 : K) * hRec
  rw [hA₁] at hX
  linear_combination -(1 / 4 : K) * γ * hX - (6 / 25 : K) * hCommon

end

end SaariVerification
