import SaariVerification.RectangleMixedSquares
import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

def mixedSixthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 25 * 3200 ^ 6 / (640000 * 720)
def mixedEighthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 35 * 3200 ^ 8 / (102400000 * 40320)

def mixedSixthFactor : ℤ[X] :=
  C mixedSixthScale * X ^ 42 * (X - 1) ^ 24 * (X + 1) ^ 24 * (X ^ 2 + 1) ^ 53 *
    (polynomialOfCoefficients mixedSingularLeftCoefficients) ^ 4 * rectangleSquareFactor ^ 2 * rectangleQuarticFactor ^ 2

def mixedEighthFactor : ℤ[X] :=
  C mixedEighthScale * X ^ 57 * (X - 1) ^ 33 * (X + 1) ^ 33 * (X ^ 2 + 1) ^ 70 *
    (polynomialOfCoefficients mixedSingularLeftCoefficients) ^ 5 * rectangleSquareFactor ^ 2 * rectangleQuarticFactor ^ 2

private def evalList (t : ℤ) (cs : List ℤ) : ℤ := evaluateCoefficients (RingHom.id ℤ) t cs

private theorem eval_polynomialOfCoefficients (cs : List ℤ) (t : ℤ) :
    (polynomialOfCoefficients cs).eval t = evalList t cs := eval₂_polynomialOfCoefficients _ _ _

private def squareAt (t : ℤ) : ℤ := t ^ 2 + 2 * t - 1
private def quarticAt (t : ℤ) : ℤ := t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1

def mixedVelocityDenominatorAt (t : ℤ) : ℤ :=
  400 * t * (t - 1) * (t + 1) * (t ^ 2 + 1) ^ 7 * evalList t mixedSingularLeftCoefficients

def mixedBSquareAt (t : ℤ) : ℤ :=
  mixedVelocityDenominatorAt t * (64 * t ^ 6 * (t ^ 2 + 1) ^ 5 * evalList t mixedSingularRightCoefficients)

def mixedPSquareAt (t : ℤ) : ℤ :=
  mixedVelocityDenominatorAt t * (2 * squareAt t * quarticAt t * evalList t mixedCramerPNumeratorCoefficients)

def mixedQSquareAt (t : ℤ) : ℤ :=
  mixedVelocityDenominatorAt t * (squareAt t * quarticAt t * evalList t mixedCramerQNumeratorCoefficients)

def mixedExpectedSixthAt (t : ℤ) : ℤ :=
  mixedSixthScale * t ^ 42 * (t - 1) ^ 24 * (t + 1) ^ 24 * (t ^ 2 + 1) ^ 53 *
    evalList t mixedSingularLeftCoefficients ^ 4 * squareAt t ^ 2 * quarticAt t ^ 2 *
    evalList t mixedRemainderLeftCoefficients

def mixedExpectedEighthAt (t : ℤ) : ℤ :=
  mixedEighthScale * t ^ 57 * (t - 1) ^ 33 * (t + 1) ^ 33 * (t ^ 2 + 1) ^ 70 *
    evalList t mixedSingularLeftCoefficients ^ 5 * squareAt t ^ 2 * quarticAt t ^ 2 *
    evalList t mixedRemainderRightCoefficients

theorem mixedVelocityDenominator_eval (t : ℤ) : mixedVelocityDenominator.eval t = mixedVelocityDenominatorAt t := by
  simp [mixedVelocityDenominator, mixedVelocityDenominatorAt, eval_mul, eval_sub, eval_add, eval_pow, eval_polynomialOfCoefficients]

theorem mixedBSquare_eval (t : ℤ) : mixedScaledBSquare.eval t = mixedBSquareAt t := by
  simp [mixedScaledBSquare, mixedBScaleNumerator, mixedBSquareAt, mixedVelocityDenominator_eval,
    eval_mul, eval_add, eval_pow, eval_polynomialOfCoefficients]

theorem mixedPSquare_eval (t : ℤ) : mixedScaledPSquare.eval t = mixedPSquareAt t := by
  simp [mixedScaledPSquare, mixedPScaleNumerator, mixedPSquareAt, mixedVelocityDenominator_eval,
    rectangleSquareFactor, rectangleQuarticFactor, squareAt, quarticAt, eval_mul, eval_add, eval_sub, eval_pow,
    eval_polynomialOfCoefficients]

theorem mixedQSquare_eval (t : ℤ) : mixedScaledQSquare.eval t = mixedQSquareAt t := by
  simp [mixedScaledQSquare, mixedQScaleNumerator, mixedQSquareAt, mixedVelocityDenominator_eval,
    rectangleSquareFactor, rectangleQuarticFactor, squareAt, quarticAt, eval_mul, eval_add, eval_sub, eval_pow,
    eval_polynomialOfCoefficients]

theorem mixedExpectedSixth_eval (t : ℤ) :
    (mixedSixthFactor * polynomialOfCoefficients mixedRemainderLeftCoefficients).eval t = mixedExpectedSixthAt t := by
  simp [mixedSixthFactor, mixedExpectedSixthAt, rectangleSquareFactor, rectangleQuarticFactor, squareAt, quarticAt,
    eval_mul, eval_add, eval_sub, eval_pow, eval_polynomialOfCoefficients]

theorem mixedExpectedEighth_eval (t : ℤ) :
    (mixedEighthFactor * polynomialOfCoefficients mixedRemainderRightCoefficients).eval t = mixedExpectedEighthAt t := by
  simp [mixedEighthFactor, mixedExpectedEighthAt, rectangleSquareFactor, rectangleQuarticFactor, squareAt, quarticAt,
    eval_mul, eval_add, eval_sub, eval_pow, eval_polynomialOfCoefficients]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
