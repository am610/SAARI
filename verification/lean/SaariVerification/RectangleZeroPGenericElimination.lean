import SaariVerification.PolynomialDenominatorClearedEval
import SaariVerification.RectangleZeroPRatioPhysical
import SaariVerification.RectangleZeroPRatioQuadratic

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

def zeroPGenericDenominator : RectangleVelocityRatioRing := C (16 * X) * zeroPRatioQuadratic

def zeroPGenericNumerator : RectangleVelocityRatioRing :=
  C (denominator ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * polynomialOfCoefficients pZeroCriticalParameterCoefficients)

/-- Eliminate the squared linear velocity from a test whose degree in
that velocity has been bounded. -/
def zeroPGenericRemainder (n degree : ℕ) : RectangleVelocityRatioRing :=
  denominatorClearedEval (zeroPRatioEvenRemainder n) degree zeroPGenericDenominator zeroPGenericNumerator

theorem zeroPGenericRemainder_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) (n degree : ℕ)
    (hPos : 0 < n) (hSmall : n ≤ 10) (hDegree : (zeroPRatioEvenRemainder n).natDegree ≤ degree) :
    let u := (t : ℂ)
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    eval₂ e (C₀ / B) (zeroPGenericRemainder n degree) = 0 := by
  intro u e
  let r := C₀ / B
  let f := eval₂RingHom e r
  let D := e denominator
  let z := (D * B) ^ 2
  have hCramer := zeroPRatioQuadratic_cramer t ht ht₁ B C₀ Q hB
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  change 16 * u * zeroPRatioQuadratic.eval₂ e r * B ^ 2 =
    (u + 1) ^ 2 * (u ^ 2 + 1) * e (polynomialOfCoefficients pZeroCriticalParameterCoefficients) at hCramer
  have hX : e X = u := eval₂_X _ _
  have hDen : f zeroPGenericDenominator = 16 * u * zeroPRatioQuadratic.eval₂ e r := by
    simp only [f, zeroPGenericDenominator, coe_eval₂RingHom, eval₂_C, eval₂_mul, map_mul, map_ofNat, hX]
  have hNum : f zeroPGenericNumerator = D ^ 2 * ((u + 1) ^ 2 * (u ^ 2 + 1) *
      e (polynomialOfCoefficients pZeroCriticalParameterCoefficients)) := by
    simp only [f, zeroPGenericNumerator, coe_eval₂RingHom, eval₂_C, map_mul, map_pow, map_add, map_one, hX, D]
    ring
  have hZ : f zeroPGenericDenominator * z = f zeroPGenericNumerator := by
    rw [hDen, hNum, show z = (D * B) ^ 2 by rfl, mul_pow]
    linear_combination D ^ 2 * hCramer
  have hTest := zeroPRatioEvenRemainder_vanishes t ht ht₁ B C₀ Q hB hTests n hPos hSmall
  change (zeroPRatioEvenRemainder n).eval₂ f z = 0 at hTest
  change f (zeroPGenericRemainder n degree) = 0
  rw [zeroPGenericRemainder, denominatorClearedEval_eq_mul_eval₂ f _ _ hDegree _ _ z hZ, hTest, mul_zero]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
