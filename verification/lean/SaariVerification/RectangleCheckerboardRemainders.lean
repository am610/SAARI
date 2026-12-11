import SaariVerification.RectangleCheckerboardCertificates
import SaariVerification.RectangleCheckerboardReplay
import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

private def sixthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 25 * 24 ^ 6 / (384 * 720)
private def eighthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 35 * 24 ^ 8 / (12288 * 40320)

/-- The sixth-order denominator factor left over after the integer
recurrence is compared with the primitive checkerboard numerator. -/
def checkerboardSixthFactor : ℤ[X] :=
  C sixthScale * X ^ 25 * (X - 1) ^ 25 * (X + 1) ^ 27 * (X ^ 2 + 1) ^ 41 *
    rectangleSquareFactor ^ 4 * rectangleQuarticFactor ^ 4

/-- The eighth-order denominator factor left over after clearing the
same shape and velocity denominators. -/
def checkerboardEighthFactor : ℤ[X] :=
  C eighthScale * X ^ 34 * (X - 1) ^ 34 * (X + 1) ^ 36 * (X ^ 2 + 1) ^ 55 *
    rectangleSquareFactor ^ 6 * rectangleQuarticFactor ^ 5

/-- The sixth-order certified remainder evaluated at an integer base. -/
def checkerboardExpectedSixthAt (t : ℤ) : ℤ :=
  sixthScale * t ^ 25 * (t - 1) ^ 25 * (t + 1) ^ 27 * (t ^ 2 + 1) ^ 41 *
    (t ^ 2 + 2 * t - 1) ^ 4 * (t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1) ^ 4 *
    evaluateCoefficients (RingHom.id ℤ) t checkerboardSixthCoefficients

/-- The eighth-order certified remainder evaluated at an integer base. -/
def checkerboardExpectedEighthAt (t : ℤ) : ℤ :=
  eighthScale * t ^ 34 * (t - 1) ^ 34 * (t + 1) ^ 36 * (t ^ 2 + 1) ^ 55 *
    (t ^ 2 + 2 * t - 1) ^ 6 * (t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1) ^ 5 *
    evaluateCoefficients (RingHom.id ℤ) t checkerboardEighthCoefficients

theorem checkerboardExpectedSixth_eval (t : ℤ) :
    (checkerboardSixthFactor * polynomialOfCoefficients checkerboardSixthCoefficients).eval t =
      checkerboardExpectedSixthAt t := by
  simp [checkerboardSixthFactor, checkerboardExpectedSixthAt, rectangleSquareFactor, rectangleQuarticFactor,
    eval_mul, eval_pow, eval_add, eval_sub, show ∀ cs : List ℤ, (polynomialOfCoefficients cs).eval t =
      evaluateCoefficients (RingHom.id ℤ) t cs from eval₂_polynomialOfCoefficients _ _]

theorem checkerboardExpectedEighth_eval (t : ℤ) :
    (checkerboardEighthFactor * polynomialOfCoefficients checkerboardEighthCoefficients).eval t =
      checkerboardExpectedEighthAt t := by
  simp [checkerboardEighthFactor, checkerboardExpectedEighthAt, rectangleSquareFactor, rectangleQuarticFactor,
    eval_mul, eval_pow, eval_add, eval_sub, show ∀ cs : List ℤ, (polynomialOfCoefficients cs).eval t =
      evaluateCoefficients (RingHom.id ℤ) t cs from eval₂_polynomialOfCoefficients _ _]

private theorem checkerboard_factors_nonzero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e checkerboardSixthFactor ≠ 0 ∧ e checkerboardEighthFactor ≠ 0 := by
  intro e
  let u := (t : ℂ)
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : u ^ 2 + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hS : u ^ 2 + 2 * u - 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast hSquare
  have hK : u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 2 * u + 1 ≠ 0 := by
    have he : t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 = (t ^ 2 - t) ^ 2 + (t + 1) ^ 2 := by ring
    have hPos : 0 < t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 := by rw [he]; positivity
    dsimp only [u]
    exact_mod_cast hPos.ne'
  have hSix : (sixthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hEight : (eighthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  constructor
  · simp only [e, checkerboardSixthFactor, rectangleSquareFactor, rectangleQuarticFactor, coe_eval₂RingHom,
      eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X, eval₂_one, eval₂_natCast,
      eval₂_C, eval₂_ofNat, Int.coe_castRingHom]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hSix (pow_ne_zero 25 h₀)) (pow_ne_zero 25 hMinus)) (pow_ne_zero 27 hPlus))
      (pow_ne_zero 41 hD)) (pow_ne_zero 4 hS)) (pow_ne_zero 4 hK)
  · simp only [e, checkerboardEighthFactor, rectangleSquareFactor, rectangleQuarticFactor, coe_eval₂RingHom,
      eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X, eval₂_one, eval₂_natCast,
      eval₂_C, eval₂_ofNat, Int.coe_castRingHom]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hEight (pow_ne_zero 34 h₀)) (pow_ne_zero 34 hMinus)) (pow_ne_zero 36 hPlus))
      (pow_ne_zero 55 hD)) (pow_ne_zero 6 hS)) (pow_ne_zero 5 hK)

/-- The two exact numerator identities suffice to exclude a physical
nonsquare rectangle with both linear velocity modes zero. -/
theorem checkerboard_exclusion_of_remainder_identities
    (h₆ : integerCheckerboardRemainder 6 =
      checkerboardEmbed (checkerboardSixthFactor * polynomialOfCoefficients checkerboardSixthCoefficients))
    (h₈ : integerCheckerboardRemainder 8 =
      checkerboardEmbed (checkerboardEighthFactor * polynomialOfCoefficients checkerboardEighthCoefficients))
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) (P Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  obtain ⟨g, hg, hZero⟩ := integerCheckerboardRemainder_vanishes t ht ht₁ hSquare P Q hTests
  obtain ⟨hf₆, hf₈⟩ := checkerboard_factors_nonzero t ht ht₁ hSquare
  have h₆' := hZero 6 (by decide) (by decide)
  have h₈' := hZero 8 (by decide) (by decide)
  rw [h₆] at h₆'
  rw [h₈] at h₈'
  have hMap p : g (checkerboardEmbed p) = eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) p :=
    DFunLike.congr_fun hg p
  rw [hMap, map_mul] at h₆' h₈'
  exact checkerboard_remainders_no_common_root _ ((mul_eq_zero.mp h₆').resolve_left hf₆)
    ((mul_eq_zero.mp h₈').resolve_left hf₈)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
