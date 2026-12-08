import SaariVerification.RectangleMixedSeventh
import SaariVerification.RectangleMixedSampleExact

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

def mixedSeventhRowConstant : ℤ[X] :=
  12 * polynomialOfCoefficients mixedSeventhSample0Coefficients - polynomialOfCoefficients mixedSeventhSample1Coefficients -
    polynomialOfCoefficients mixedSeventhSample2Coefficients - polynomialOfCoefficients mixedSeventhSample3Coefficients

def mixedSeventhRowB : ℤ[X] :=
  polynomialOfCoefficients mixedSeventhSample1Coefficients - 2 * polynomialOfCoefficients mixedSeventhSample0Coefficients

def mixedSeventhRowP : ℤ[X] :=
  polynomialOfCoefficients mixedSeventhSample2Coefficients - 2 * polynomialOfCoefficients mixedSeventhSample0Coefficients

def mixedSeventhRowQ : ℤ[X] :=
  polynomialOfCoefficients mixedSeventhSample3Coefficients - 2 * polynomialOfCoefficients mixedSeventhSample0Coefficients

set_option maxHeartbeats 2000000 in
/-- Four exact samples determine the entire mixed seventh test, and
therefore the third linear equation in the squared velocity modes. -/
theorem mixedSeventhRow_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTest : let u := (t : ℂ)
      let ρ := -(1 - u ^ 2) ^ 3 / (2 * u) ^ 3
      MvPolynomial.eval (![B, ρ * B, P, Q] : Fin 4 → ℂ) (rationalRectangleInertiaPolynomial u 7) = 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e mixedSeventhRowConstant + e mixedSeventhRowB * B ^ 2 + e mixedSeventhRowP * P ^ 2 + e mixedSeventhRowQ * Q ^ 2 = 0 := by
  intro e
  let u := (t : ℂ)
  let a := 1 - u ^ 2
  let b := 2 * u
  let d := 1 + u ^ 2
  let ρ := -a ^ 3 / b ^ 3
  let G := e denominator ^ 30 * b ^ 21
  let T := e mixedSeventhSampleFactor
  let R (i : Fin 4) := e (polynomialOfCoefficients (mixedSeventhSampleCoefficients i))
  obtain ⟨L, A₀, A₁, A₂, hForm⟩ := rectangle_mixed_seventh_row a b d ρ
  have hSample (i : Fin 4) : G *
      MvPolynomial.eval (![(mixedSampleB i : ℂ), ρ * (mixedSampleB i : ℂ), (mixedSampleP i : ℂ), (mixedSampleQ i : ℂ)] : Fin 4 → ℂ)
        (rectangleInertiaPolynomial a b d 7) = T * R i := by
    have hs := (mixedSeventhSampleIntegerPolynomial_complex i t ht ht₁).symm
    rw [mixedSeventhSample_identity] at hs
    simpa only [mixedSeventhSampleExpected, map_mul] using hs
  have h0 : G * (L + A₀ + A₁ + A₂) = T * R 0 := by
    have hs := hSample 0
    rw [hForm] at hs
    simpa [mixedSampleB, mixedSampleP, mixedSampleQ, Fin.ext_iff] using hs
  have h1 : G * (2 * (L + A₀ * 4 + A₁ + A₂)) = T * R 1 := by
    have hs := hSample 1
    rw [hForm] at hs
    norm_num [mixedSampleB, mixedSampleP, mixedSampleQ, Fin.ext_iff] at hs
    exact hs
  have h2 : G * (2 * (L + A₀ + A₁ * 4 + A₂)) = T * R 2 := by
    have hs := hSample 2
    rw [hForm] at hs
    norm_num [mixedSampleB, mixedSampleP, mixedSampleQ, Fin.ext_iff] at hs
    exact hs
  have h3 : G * (2 * (L + A₀ + A₁ + A₂ * 4)) = T * R 3 := by
    have hs := hSample 3
    rw [hForm] at hs
    norm_num [mixedSampleB, mixedSampleP, mixedSampleQ, Fin.ext_iff] at hs
    exact hs
  have hZero : L + A₀ * B ^ 2 + A₁ * P ^ 2 + A₂ * Q ^ 2 = 0 := by
    change MvPolynomial.eval (![B, ρ * B, P, Q] : Fin 4 → ℂ) (rectangleInertiaPolynomial a b d 7) = 0 at hTest
    rw [hForm] at hTest
    exact (mul_eq_zero.mp hTest).resolve_left (mul_ne_zero (mul_ne_zero hB hP) hQ)
  have hT : T ≠ 0 := mixedSeventhSampleFactor_ne_zero t ht ht₁
  apply (mul_eq_zero.mp ?_).resolve_left hT
  simp only [mixedSeventhRowConstant, mixedSeventhRowB, mixedSeventhRowP, mixedSeventhRowQ, map_sub,
    map_mul, map_ofNat]
  change T * ((12 * R 0 - R 1 - R 2 - R 3) + (R 1 - 2 * R 0) * B ^ 2 +
    (R 2 - 2 * R 0) * P ^ 2 + (R 3 - 2 * R 0) * Q ^ 2) = 0
  linear_combination -(12 - 2 * B ^ 2 - 2 * P ^ 2 - 2 * Q ^ 2) * h0 - (B ^ 2 - 1) * h1 -
    (P ^ 2 - 1) * h2 - (Q ^ 2 - 1) * h3 + 6 * G * hZero

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
