import SaariVerification.RectangleMixedSeventhData
import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

def mixedSeventhSampleCoefficients (i : Fin 4) : List ℤ :=
  ![mixedSeventhSample0Coefficients, mixedSeventhSample1Coefficients,
    mixedSeventhSample2Coefficients, mixedSeventhSample3Coefficients] i

noncomputable def mixedSeventhSampleFactor : ℤ[X] :=
  C mixedSeventhSampleScale * X ^ 42 * (X - 1) ^ 27 * (X + 1) ^ 27 * (X ^ 2 + 1) ^ 25

noncomputable def mixedSeventhSampleExpected (i : Fin 4) : ℤ[X] :=
  mixedSeventhSampleFactor * polynomialOfCoefficients (mixedSeventhSampleCoefficients i)

def mixedSeventhSampleExpectedAt (i : Fin 4) (t : ℤ) : ℤ :=
  mixedSeventhSampleScale * t ^ 42 * (t - 1) ^ 27 * (t + 1) ^ 27 * (t ^ 2 + 1) ^ 25 *
    evaluateCoefficients (RingHom.id ℤ) t (mixedSeventhSampleCoefficients i)

theorem mixedSeventhSampleExpected_eval (i : Fin 4) (t : ℤ) :
    (mixedSeventhSampleExpected i).eval t = mixedSeventhSampleExpectedAt i t := by
  simp [mixedSeventhSampleExpected, mixedSeventhSampleExpectedAt, mixedSeventhSampleFactor,
    eval_mul, eval_pow, eval_sub, eval_add, show ∀ cs : List ℤ,
      (polynomialOfCoefficients cs).eval t = evaluateCoefficients (RingHom.id ℤ) t cs from
      fun cs => eval₂_polynomialOfCoefficients _ _ cs]

theorem mixedSeventhSampleFactor_ne_zero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) mixedSeventhSampleFactor ≠ 0 := by
  let u := (t : ℂ)
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : u ^ 2 + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hScale : (mixedSeventhSampleScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  simp only [mixedSeventhSampleFactor, coe_eval₂RingHom, eval₂_mul, eval₂_pow, eval₂_add, eval₂_sub,
    eval₂_C, eval₂_X, eval₂_one, Int.coe_castRingHom]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hScale (pow_ne_zero 42 h₀))
    (pow_ne_zero 27 hMinus)) (pow_ne_zero 27 hPlus)) (pow_ne_zero 25 hD)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
