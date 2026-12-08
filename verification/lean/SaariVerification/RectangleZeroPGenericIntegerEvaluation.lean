import SaariVerification.RectangleZeroPGenericReplay
import SaariVerification.RectangleZeroPCriticalFactorRing
import SaariVerification.RectangleZeroPSparseReplay
import SaariVerification.CoefficientListReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState RectangleCoefficientScalars ZeroPCriticalFactorRing

def genericDenominatorAtInteger (u r : ℤ) : ℤ :=
  16 * u * (hornerCoefficients u pZeroRatioLeadingCoefficients * r ^ 2 +
    hornerCoefficients u middleCoefficients * r + hornerCoefficients u lastCoefficients)

def genericNumeratorAtInteger (u : ℤ) : ℤ :=
  zeroPRatioDenominatorAt u ^ 2 * (u + 1) ^ 2 * (u ^ 2 + 1) *
    hornerCoefficients u pZeroCriticalParameterCoefficients

def genericQSquareAtInteger (u r : ℤ) : ℤ :=
  zeroPRatioQSquareAt u r 0 * genericDenominatorAtInteger u r -
    ((2 * u) ^ 2 + (1 - u ^ 2) ^ 2 * r ^ 2) * genericNumeratorAtInteger u

theorem denominatorEvaluation (u r : ℤ) :
    zeroPGenericDenominator.eval₂ (evalRingHom u) r = genericDenominatorAtInteger u r := by
  rw [zeroPGenericDenominator, zeroPRatioQuadratic, zeroPRatioFirst, middle_eq_coefficients, last_eq_coefficients]
  simp only [eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat,
    coe_evalRingHom, eval_mul, eval_X, eval_ofNat, eval_polynomialOfCoefficients, genericDenominatorAtInteger]

private theorem numeratorEvaluation (u r : ℤ) :
    zeroPGenericNumerator.eval₂ (evalRingHom u) r = genericNumeratorAtInteger u := by
  rw [zeroPGenericNumerator, eval₂_C]
  simp only [coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_polynomialOfCoefficients,
    genericNumeratorAtInteger]
  exact congrArg (fun d => d ^ 2 * (u + 1) ^ 2 * (u ^ 2 + 1) *
    hornerCoefficients u pZeroCriticalParameterCoefficients) (eval₂_denominator _ _)

private theorem potentialEvaluation (u r : ℤ) :
    zeroPRatioScaledPotential.eval u = zeroPRatioQSquareAt u r 0 := by
  have h := zeroPRatioQSquareAt_eq u r 0
  change zeroPRatioQSquare.eval₂ (eval₂RingHom (evalRingHom u) r) 0 = _ at h
  rw [zeroPRatioQSquare_eval_over, mul_zero, sub_zero, coe_evalRingHom] at h
  exact h

private theorem qSquareEvaluation (u r : ℤ) :
    zeroPGenericScaledQSquare.eval₂ (evalRingHom u) r = genericQSquareAtInteger u r := by
  rw [zeroPGenericScaledQSquare]
  simp only [eval₂_sub, eval₂_mul, eval₂_add, eval₂_C, eval₂_pow, eval₂_X, coe_evalRingHom,
    eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, genericQSquareAtInteger]
  rw [potentialEvaluation u r, denominatorEvaluation, numeratorEvaluation]

/-- The packed recurrence uses a sparse quadratic algebra over the
integers and the same position and inverse-cube updates as the polynomial. -/
def genericSparseInertiaAtInteger (u r : ℤ) (n : ℕ) : ℤ :=
  let x := genericNumeratorAtInteger u
  let q := genericQSquareAtInteger u r
  let E := sparseTwoSquareEmbed x q
  let D := zeroPRatioDenominatorAt u
  let a := E (1 - u ^ 2)
  let b := E (2 * u)
  let vB := SparseSquareExtension.C SparseSquareExtension.root
  let vQ := SparseSquareExtension.root
  let c := (scalarsWithForce (clearedScalarsAt u) (D ^ 2 * genericDenominatorAtInteger u r)).map E
  (computeClearedInertia (E D) (rectangleInitialPosition a b)
    (rectangleInitialVelocity a b vB (E r * vB) 0 vQ) c n).constant.constant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem zeroPGenericScaledEvenRemainder_eval_integer (u r : ℤ) (n : ℕ) :
    (zeroPGenericScaledEvenRemainder n).eval₂ (evalRingHom u) r =
      genericSparseInertiaAtInteger u r n := by
  have he := zeroPGenericScaledEvenRemainder_evaluate u r n
  change (zeroPGenericScaledEvenRemainder n).eval₂ (evalRingHom u) r =
    zeroPGenericScaledAt u r (zeroPGenericNumerator.eval₂ (evalRingHom u) r)
      (zeroPGenericScaledQSquare.eval₂ (evalRingHom u) r)
      (zeroPGenericDenominator.eval₂ (evalRingHom u) r) n at he
  rw [he, numeratorEvaluation, qSquareEvaluation, denominatorEvaluation]
  let x := genericNumeratorAtInteger u
  let q := genericQSquareAtInteger u r
  let δ := genericDenominatorAtInteger u r
  let E := sparseTwoSquareEmbed x q
  let T := twoSquareEmbed x q
  let F := sparseTwoSquareToDense x q
  let D := zeroPRatioDenominatorAt u
  have hE (v : ℤ) : F (E v) = T v := rfl
  have hB : F (SparseSquareExtension.C SparseSquareExtension.root) = SquareExtension.C SquareExtension.root := by
    unfold F sparseTwoSquareToDense
    rw [SparseSquareExtension.mapToSquareExtension_C]
    rfl
  have hQ : F SparseSquareExtension.root = SquareExtension.root := by
    unfold F sparseTwoSquareToDense
    rw [SparseSquareExtension.mapToSquareExtension_root]
  have hScalars : ((clearedScalarsAt u).map E).map F = (clearedScalarsAt u).map T := by
    change (clearedScalarsAt u).map (F.comp E) = _
    rw [show F.comp E = T from RingHom.ext hE]
  have hTable : F (computeClearedInertia (E D) (rectangleInitialPosition (E (1 - u ^ 2)) (E (2 * u)))
      (rectangleInitialVelocity (E (1 - u ^ 2)) (E (2 * u)) (SparseSquareExtension.C SparseSquareExtension.root)
        (E r * SparseSquareExtension.C SparseSquareExtension.root) 0 SparseSquareExtension.root)
      ((scalarsWithForce (clearedScalarsAt u) (D ^ 2 * δ)).map E) n) =
    computeClearedInertia (T D) (rectangleInitialPosition (T (1 - u ^ 2)) (T (2 * u)))
      (rectangleInitialVelocity (T (1 - u ^ 2)) (T (2 * u)) (SquareExtension.C SquareExtension.root)
        (T r * SquareExtension.C SquareExtension.root) 0 SquareExtension.root)
      (scalarsWithForce ((clearedScalarsAt u).map T) ((T D) ^ 2 * T δ)) n := by
    rw [computeClearedInertia_eq, clearedTableInertia_map, computeClearedInertia_eq]
    simp only [scalarsWithForce_map, rectangleInitialPosition_map, rectangleInitialVelocity_map,
      map_zero, map_mul, map_pow, hE, hB, hQ, hScalars]
  exact (congrArg (fun y : TwoSquareRing x q => y.constant.constant) hTable).symm

end SaariVerification.NewtonianTrajectory.RectangleCertificate
