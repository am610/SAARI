import SaariVerification.RectangleCheckerboardRemainders
import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState

private def squareAt (t : ℤ) : ℤ := t ^ 2 + 2 * t - 1
private def quarticAt (t : ℤ) : ℤ := t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1

private def velocityDenominatorAt (t : ℤ) : ℤ :=
  24 * t * squareAt t * quarticAt t * (t ^ 2 + 1) ^ 4 * (t - 1) * (t + 1)

private def pSquareAt (t : ℤ) : ℤ := velocityDenominatorAt t *
  (evaluateCoefficients (RingHom.id ℤ) t pZeroCriticalParameterCoefficients * (t - 1) * (t + 1) ^ 3)

private def qSquareAt (t : ℤ) : ℤ := velocityDenominatorAt t *
  (-(4 * t * evaluateCoefficients (RingHom.id ℤ) t qZeroCriticalParameterCoefficients))

private theorem velocityDenominator_eval (t : ℤ) : checkerboardVelocityDenominator.eval t = velocityDenominatorAt t := by
  simp [checkerboardVelocityDenominator, velocityDenominatorAt, rectangleSquareFactor, rectangleQuarticFactor,
    squareAt, quarticAt, eval_mul, eval_pow, eval_add, eval_sub]

private theorem pSquare_eval (t : ℤ) : checkerboardScaledPSquare.eval t = pSquareAt t := by
  simp only [checkerboardScaledPSquare, pSquareAt, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one,
    velocityDenominator_eval, show ∀ cs : List ℤ, (polynomialOfCoefficients cs).eval t =
      evaluateCoefficients (RingHom.id ℤ) t cs from eval₂_polynomialOfCoefficients _ _]

private theorem qSquare_eval (t : ℤ) : checkerboardScaledQSquare.eval t = qSquareAt t := by
  simp only [checkerboardScaledQSquare, qSquareAt, eval_mul, eval_neg, eval_X, eval_ofNat,
    velocityDenominator_eval, show ∀ cs : List ℤ, (polynomialOfCoefficients cs).eval t =
      evaluateCoefficients (RingHom.id ℤ) t cs from eval₂_polynomialOfCoefficients _ _]

abbrev CheckerboardAtInteger (t : ℤ) :=
  SquareExtension (SquareExtension ℤ (pSquareAt t)) (SquareExtension.C (qSquareAt t))

/-- Evaluate the four polynomial coefficients of the checkerboard algebra. -/
noncomputable def checkerboardIntegerEvaluation (t : ℤ) : CheckerboardCoefficientRing →+* CheckerboardAtInteger t :=
  SquareExtension.map (SquareExtension.map (evalRingHom t) (pSquare_eval t)) (by
    rw [SquareExtension.map_C]
    exact congrArg SquareExtension.C (qSquare_eval t))

private def denominatorAt (t : ℤ) : ℤ := (Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2))

/-- The cleared coefficient recurrence evaluated on ordinary integers
and their two adjoining square roots. -/
def checkerboardRemainderAtInteger (t : ℤ) (n : ℕ) : CheckerboardAtInteger t :=
  let B : ℤ →+* CheckerboardAtInteger t := SquareExtension.C.comp SquareExtension.C
  let x := rectangleInitialPosition (B (1 - t ^ 2)) (B (2 * t))
  let v := rectangleInitialVelocity (B (1 - t ^ 2)) (B (2 * t)) 0 0
    (SquareExtension.C SquareExtension.root) SquareExtension.root
  let D := B (denominatorAt t)
  let c := scalarsWithForce ((integerClearedScalarsAt t).map B) (B (velocityDenominatorAt t) ^ 2)
  (computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n

set_option maxHeartbeats 1700000 in
/-- Evaluating the symbolic recurrence at an integer is exactly the
ordinary integer calculation over the two quadratic relations. -/
theorem checkerboardIntegerEvaluation_remainder (t : ℤ) (n : ℕ) :
    checkerboardIntegerEvaluation t (integerCheckerboardRemainder n) = checkerboardRemainderAtInteger t n := by
  let e := checkerboardIntegerEvaluation t
  let B : ℤ →+* CheckerboardAtInteger t := SquareExtension.C.comp SquareExtension.C
  have hB (p : ℤ[X]) : e (checkerboardEmbed p) = B (p.eval t) := by
    simp [e, B, checkerboardIntegerEvaluation, checkerboardEmbed]
  have hDen : e (checkerboardEmbed denominator) = B (denominatorAt t) := by
    rw [hB]
    exact congrArg B (eval₂_denominator (RingHom.id ℤ) t)
  have hX : (fun j i => e (rectangleInitialPosition (checkerboardEmbed (1 - X ^ 2))
      (checkerboardEmbed (2 * X)) j i)) = rectangleInitialPosition (B (1 - t ^ 2)) (B (2 * t)) := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [rectangleInitialPosition, rectangleX, rectangleY, hB, eval_sub, eval_mul, eval_pow]
  have hV : (fun j i => e (rectangleInitialVelocity (checkerboardEmbed (1 - X ^ 2))
      (checkerboardEmbed (2 * X)) 0 0 (SquareExtension.C SquareExtension.root) SquareExtension.root j i)) =
      rectangleInitialVelocity (B (1 - t ^ 2)) (B (2 * t)) 0 0
        (SquareExtension.C SquareExtension.root) SquareExtension.root := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign, hB, e, checkerboardIntegerEvaluation]
  have hc : (integerClearedScalars.map checkerboardEmbed).map e =
      (integerClearedScalars.map (evalRingHom t)).map B := by
    cases integerClearedScalars
    simp only [RectangleCoefficientScalars.map, hB, coe_evalRingHom]
  change e (integerCheckerboardRemainder n) = _
  rw [integerCheckerboardRemainder, computeClearedTable_toState, clearedInertiaCoefficient_map,
    computeCleared_map, hDen, hX, hV, scalarsWithForce_map, hc, integerClearedScalars_eval, map_pow,
    hB, velocityDenominator_eval]
  simp only [checkerboardRemainderAtInteger, computeClearedTable_toState]
  rfl

end SaariVerification.NewtonianTrajectory.RectangleCertificate
