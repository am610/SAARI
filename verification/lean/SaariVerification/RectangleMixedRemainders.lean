import SaariVerification.RectangleMixedReplay
import SaariVerification.RectangleMixedRemainderValues

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private theorem mixed_remainder_factors_nonzero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hs : t ^ 2 + 2 * t - 1 ≠ 0)
    (hDet : (polynomialOfCoefficients mixedSingularLeftCoefficients).eval₂ (Int.castRingHom ℂ) (t : ℂ) ≠ 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e mixedSixthFactor ≠ 0 ∧ e mixedEighthFactor ≠ 0 := by
  intro e
  let u := (t : ℂ)
  let D := polynomialOfCoefficients mixedSingularLeftCoefficients
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : u ^ 2 + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hS : e rectangleSquareFactor ≠ 0 := by
    have he : e rectangleSquareFactor = u ^ 2 + 2 * u - 1 := by simp [e, rectangleSquareFactor, eval₂_mul, u]
    rw [he]
    dsimp only [u]
    exact_mod_cast hs
  have hK : e rectangleQuarticFactor ≠ 0 := by
    have he : e rectangleQuarticFactor = u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 2 * u + 1 := by
      simp [e, rectangleQuarticFactor, eval₂_mul, eval₂_pow, eval₂_add, eval₂_sub, u]
    rw [he]
    have hPos : 0 < t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 := by
      rw [show t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 = (t ^ 2 - t) ^ 2 + (t + 1) ^ 2 by ring]
      positivity
    dsimp only [u]
    exact_mod_cast hPos.ne'
  have hSix : (mixedSixthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hEight : (mixedEighthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hCast (c : ℤ) : e (C c) = (c : ℂ) := eval₂_C _ _
  have hX : e X = u := eval₂_X _ _
  have hl (v : ℂ) (hv : v ≠ 0) (p q r s m : ℕ) :
      v * u ^ p * (u - 1) ^ q * (u + 1) ^ r * (u ^ 2 + 1) ^ s * e D ^ m *
        e rectangleSquareFactor ^ 2 * e rectangleQuarticFactor ^ 2 ≠ 0 := by
    have hSides := mul_ne_zero (mul_ne_zero (mul_ne_zero hv (pow_ne_zero p h₀))
      (pow_ne_zero q hMinus)) (pow_ne_zero r hPlus)
    have hShape := mul_ne_zero (mul_ne_zero hSides (pow_ne_zero s hD)) (pow_ne_zero m hDet)
    exact mul_ne_zero (mul_ne_zero hShape (pow_ne_zero 2 hS)) (pow_ne_zero 2 hK)
  constructor
  · simp only [mixedSixthFactor, map_mul, map_sub, map_add, map_pow, map_one, hCast, hX]
    exact hl _ hSix _ _ _ _ _
  · simp only [mixedEighthFactor, map_mul, map_sub, map_add, map_pow, map_one, hCast, hX]
    exact hl _ hEight _ _ _ _ _

theorem mixed_exclusion_of_remainder_identities
    (h₆ : (integerMixedRemainder 6).constant.constant.constant = mixedSixthFactor * polynomialOfCoefficients mixedRemainderLeftCoefficients)
    (h₈ : (integerMixedRemainder 8).constant.constant.constant = mixedEighthFactor * polynomialOfCoefficients mixedRemainderRightCoefficients)
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hs : t ^ 2 + 2 * t - 1 ≠ 0) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  obtain ⟨hD, _, _, _, _, _⟩ := rationalRectangle_mixed_scaledSquares t ht ht₁ B C₀ P Q hB hP hQ
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  obtain ⟨hf₆, hf₈⟩ := mixed_remainder_factors_nonzero t ht ht₁ hs hD
  have h₆' := integerMixedRemainder_constant_vanishes t ht ht₁ B C₀ P Q hB hP hQ hTests 6 (by decide) (by decide) (by decide)
  have h₈' := integerMixedRemainder_constant_vanishes t ht ht₁ B C₀ P Q hB hP hQ hTests 8 (by decide) (by decide) (by decide)
  let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
  change e (integerMixedRemainder 6).constant.constant.constant = 0 at h₆'
  change e (integerMixedRemainder 8).constant.constant.constant = 0 at h₈'
  rw [h₆, map_mul] at h₆'
  rw [h₈, map_mul] at h₈'
  exact mixedRemainder_no_common_complex_root _ ((mul_eq_zero.mp h₆').resolve_left hf₆)
    ((mul_eq_zero.mp h₈').resolve_left hf₈)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
