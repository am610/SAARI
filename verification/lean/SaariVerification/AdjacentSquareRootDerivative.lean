import SaariVerification.DifferentialPolynomials
import SaariVerification.AdjacentTangentialLowerOrder

/-!
The two single-square-root terms of the higher-order adjacent
identity retain nonzero coefficients after three differentiations.
-/
namespace SaariVerification

set_option maxHeartbeats 1800000 in
/-- The normalized term `(t - c) * t * s` stays in the class of
    `s` after three derivatives, with nonzero rational coefficient. -/
theorem adjacent_single_square_root_third_derivative {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (s t c : F) (ht : D t = 1) (hc : D c = 0)
    (hs : s ^ 2 = t) :
    let g := (t - c) * t * s
    let a := 3 * (5 * t + c) / (8 * t ^ 2)
    a ≠ 0 ∧ D (D (D g)) = a * s := by
  intro g a
  have ht₀ : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hs₀ : s ≠ 0 := fun h => ht₀ (by simpa [h] using hs.symm)
  have hTwo : D (2 : F) = 0 := D.map_natCast 2
  have hThree : D (3 : F) = 0 := D.map_natCast 3
  have hFour : D (4 : F) = 0 := D.map_natCast 4
  have hFive : D (5 : F) = 0 := D.map_natCast 5
  have hFifteen : D (15 : F) = 0 := D.map_natCast 15
  have hDs : D s = (2 * s)⁻¹ := by
    have h := congrArg D hs
    simp only [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ht] at h
    apply eq_inv_of_mul_eq_one_left
    linear_combination h
  have hG : g = s ^ 5 - c * s ^ 3 := by
    dsimp only [g]
    rw [← hs]
    ring
  have hFirst : D g = (5 * s ^ 3 - 3 * c * s) / 2 := by
    rw [hG]
    simp only [map_sub, D.leibniz_pow, D.leibniz, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, hc, mul_zero, add_zero, hDs]
    field_simp [hs₀]
    ring
  have hSecond : D (D g) = (15 * s - 3 * c / s) / 4 := by
    rw [hFirst, D.leibniz_div_const _ 2 hTwo]
    simp only [D.leibniz_pow, D.leibniz, map_sub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub, hc, hThree, hFive, mul_zero, add_zero, hDs, div_eq_mul_inv]
    field_simp [hs₀]
    ring
  have hThird : D (D (D g)) = (15 / s + 3 * c / s ^ 3) / 8 := by
    rw [hSecond, D.leibniz_div_const _ 4 hFour]
    simp only [D.leibniz_div, D.leibniz, D.leibniz_inv, map_sub, smul_eq_mul, hc, hThree, hFifteen,
      mul_zero, zero_add, zero_sub, hDs, div_eq_mul_inv]
    simp only [← inv_pow]
    field_simp [hs₀]
    ring_nf
    have hs₄ : s ^ 4 * s⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs₀, one_pow]
    linear_combination (3 * c * s + 15 * s ^ 3) * hs₄
  have hNum : 5 * t + c ≠ 0 := by
    intro h
    have hD := congrArg D h
    simp only [map_add, D.leibniz, smul_eq_mul, hc, ht, hFive, mul_zero, mul_one,
      add_zero, map_zero] at hD
    exact (by norm_num : (5 : F) ≠ 0) hD
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hNum) (mul_ne_zero (by norm_num) (pow_ne_zero _ ht₀)), ?_⟩
  rw [hThird]
  dsimp only [a]
  rw [← hs]
  field_simp [hs₀]
  ring

/-- The same formula applies to a square root of a nonzero constant
    multiple of the affine parameter. No square root of that constant is needed. -/
theorem adjacent_scaled_square_root_third_derivative {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (s t c a : F) (ht : D t = 1) (hc : D c = 0)
    (ha : a ≠ 0) (hDa : D a = 0) (hs : s ^ 2 = a * t) :
    let g := (t - c) * t * s
    let q := 3 * (5 * t + c) / (8 * t ^ 2)
    q ≠ 0 ∧ D (D (D g)) = q * s := by
  intro g q
  let E : Derivation k F F := a⁻¹ • D
  have hE (x : F) : E x = a⁻¹ * D x := rfl
  have hT : E (a * t) = 1 := by
    rw [hE, D.leibniz, smul_eq_mul, smul_eq_mul, ht, hDa, mul_one, mul_zero, add_zero,
      inv_mul_cancel₀ ha]
  have hC : E (a * c) = 0 := by
    rw [hE, D.leibniz, smul_eq_mul, smul_eq_mul, hc, hDa, mul_zero, mul_zero, add_zero, mul_zero]
  obtain ⟨hP, hThird⟩ := adjacent_single_square_root_third_derivative E s (a * t) (a * c) hT hC hs
  have hT₀ : t ≠ 0 := by
    intro hZero
    rw [hZero, D.map_zero] at ht
    exact zero_ne_one ht
  have hQ : 3 * (5 * (a * t) + a * c) / (8 * (a * t) ^ 2) = a⁻¹ * q := by
    dsimp only [q]
    field_simp [ha, hT₀]
    ring
  change 3 * (5 * (a * t) + a * c) / (8 * (a * t) ^ 2) ≠ 0 at hP
  change E (E (E ((a * t - a * c) * (a * t) * s))) =
    3 * (5 * (a * t) + a * c) / (8 * (a * t) ^ 2) * s at hThird
  rw [hQ] at hP hThird
  have hG : (a * t - a * c) * (a * t) * s = a ^ 2 * g := by
    dsimp only [g]
    ring
  have hE₀ : E a = 0 := by rw [hE, hDa, mul_zero]
  have hEpow : E (a ^ 2) = 0 := by rw [E.leibniz_pow, hE₀, smul_zero, nsmul_zero]
  have hEInv : D a⁻¹ = 0 := by rw [D.leibniz_inv, hDa, smul_zero]
  have hScale₃ : E (E (E g)) = a⁻¹ ^ 3 * D (D (D g)) := by
    simp only [hE, D.leibniz, smul_eq_mul, hEInv, mul_zero, add_zero]
    ring
  have hLift : E (E (E (a ^ 2 * g))) = a ^ 2 * E (E (E g)) := by
    rw [derivation_three_apply_mul, hEpow, E.map_zero, E.map_zero]
    ring
  have hCoeff : a ^ 2 * a⁻¹ ^ 3 = a⁻¹ := by
    field_simp [ha]
    ring
  rw [hG, hLift, hScale₃, ← mul_assoc, hCoeff, mul_assoc] at hThird
  exact ⟨fun hz => hP (by rw [hz, mul_zero]),
    mul_left_cancel₀ (inv_ne_zero ha) hThird⟩

end SaariVerification
