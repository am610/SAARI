import SaariVerification.RectangleLeadingCoefficients
import SaariVerification.RectangleCertificateSpecialization

namespace SaariVerification.RectangleCertificates

open Polynomial

noncomputable section

/-- The numerator for the squared linear velocity obtained by
eliminating the remaining squared checkerboard mode from orders two
and four. The surviving mode uses reciprocal `r`, with `s` the other
side reciprocal. -/
def rectangleCramerNumerator (a b h k g r s : ℂ) : ℂ :=
  64 * (h + k + g) * (2 * r ^ 3 - s ^ 3) +
    256 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2)

private theorem cramer_common_denominator (a b h k g r s D : ℂ) (hD : D ≠ 0) :
    rectangleCramerNumerator a b (h / D) (k / D) (g / D) (r / D) (s / D) =
      (64 * (h + k + g) * (2 * r ^ 3 - s ^ 3) * D ^ 2 +
        256 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2)) / D ^ 6 := by
  have hSum : h / D + k / D + g / D = (h + k + g) / D := by rw [add_div, add_div]
  have hDiff : 2 * (r / D) ^ 3 - (s / D) ^ 3 = (2 * r ^ 3 - s ^ 3) / D ^ 3 := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div]
  have hSquare (x y : ℂ) : ((x / D) ^ 3 + (y / D) ^ 3) ^ 2 = (x ^ 3 + y ^ 3) ^ 2 / D ^ 6 := by
    rw [div_pow, div_pow, ← add_div, div_pow, ← pow_mul]
  rw [rectangleCramerNumerator, hSum, hDiff, hSquare h g, hSquare k g]
  field_simp [hD]
  ring

set_option maxHeartbeats 3300000 in
/-- The degree-twelve factors are exactly the numerators of the
two constant Cramer expressions for the order-two and order-four
rows. Their denominators are units on the physical parameter interval. -/
theorem rationalRectangle_criticalCramerNumerators (t : ℂ) (h₀ : t ≠ 0)
    (hMinus : t - 1 ≠ 0) (hPlus : t + 1 ≠ 0) (hD : t ^ 2 + 1 ≠ 0) :
    let a := 1 - t ^ 2
    let b := 2 * t
    let h := (2 * a)⁻¹
    let k := (2 * b)⁻¹
    let g := (2 * (1 + t ^ 2))⁻¹
    (rectangleCramerNumerator a b h k g k h =
      (polynomialOfCoefficients pZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) t /
        (4 * t ^ 4 * (t - 1) ^ 3 * (t + 1) * (t ^ 2 + 1) ^ 4)) ∧
    (rectangleCramerNumerator a b h k g h k =
      (polynomialOfCoefficients qZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) t /
        (t ^ 3 * (t - 1) ^ 4 * (t + 1) ^ 4 * (t ^ 2 + 1) ^ 4)) := by
  dsimp only
  let D := 4 * t * (t - 1) * (t + 1) * (t ^ 2 + 1)
  let h := -2 * t * (t ^ 2 + 1)
  let k := (t - 1) * (t + 1) * (t ^ 2 + 1)
  let g := 2 * t * (t - 1) * (t + 1)
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  have hFour : (4 : ℂ) ≠ 0 := by norm_num
  have hD₀ : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hFour h₀) hMinus) hPlus) hD
  have hDiv (p z : ℂ) (hp : p ≠ 0) (he : p * z = D) : p⁻¹ = z / D := by
    apply (eq_div_iff hD₀).mpr
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have hA₀ : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = -(t - 1) * (t + 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hMinus) hPlus
  have hInvA : (2 * (1 - t ^ 2))⁻¹ = h / D := hDiv _ _ (mul_ne_zero hTwo hA₀) (by dsimp [h, D]; ring)
  have hInvB : (2 * (2 * t))⁻¹ = k / D :=
    hDiv _ _ (mul_ne_zero hTwo (mul_ne_zero hTwo h₀)) (by dsimp [k, D]; ring)
  have hInvD : (2 * (1 + t ^ 2))⁻¹ = g / D := by
    apply hDiv _ _ (mul_ne_zero hTwo (by rwa [add_comm 1]))
    dsimp [g, D]
    ring
  constructor
  · rw [hInvA, hInvB, hInvD, cramer_common_denominator _ _ _ _ _ _ _ _ hD₀]
    apply (div_eq_div_iff (pow_ne_zero 6 hD₀)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hFour (pow_ne_zero 4 h₀))
        (pow_ne_zero 3 hMinus)) hPlus) (pow_ne_zero 4 hD))).mpr
    simp only [h, k, g, D, pZeroCriticalParameterCoefficients, polynomialOfCoefficients,
      List.cons_append, List.nil_append, eval₂_zero, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
    ring
  · rw [hInvA, hInvB, hInvD, cramer_common_denominator _ _ _ _ _ _ _ _ hD₀]
    apply (div_eq_div_iff (pow_ne_zero 6 hD₀)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₀) (pow_ne_zero 4 hMinus))
        (pow_ne_zero 4 hPlus)) (pow_ne_zero 4 hD))).mpr
    simp only [h, k, g, D, qZeroCriticalParameterCoefficients, polynomialOfCoefficients,
      List.cons_append, List.nil_append, eval₂_zero, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom]
    ring

end

end SaariVerification.RectangleCertificates
