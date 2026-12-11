import SaariVerification.RectangleZeroPRatioRecurrence
import SaariVerification.RectangleClearedTableMap
import SaariVerification.RectangleClearedTruncation
import SaariVerification.RectangleInitialDataMap

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

variable {R : Type*} [CommRing R]

def zeroPRatioDenominatorAt (u : R) : R :=
  (Nat.factorial 11 : R) * (2 * (1 - u ^ 2)) * (2 * (2 * u)) * (2 * (1 + u ^ 2))

structure ZeroPRatioInputs (u r x : R) where
  denominator : TwoSquareRing x (zeroPRatioQSquareAt u r x)
  position : RectanglePositionLayer (TwoSquareRing x (zeroPRatioQSquareAt u r x))
  velocity : RectanglePositionLayer (TwoSquareRing x (zeroPRatioQSquareAt u r x))
  scalars : RectangleCoefficientScalars (TwoSquareRing x (zeroPRatioQSquareAt u r x))

/-- The numerator recurrence specialized directly in a coefficient ring. -/
def zeroPRatioInputsAt (u r x : R) : ZeroPRatioInputs u r x :=
  let E := twoSquareEmbed x (zeroPRatioQSquareAt u r x)
  let D := E (zeroPRatioDenominatorAt u)
  let a := E (1 - u ^ 2)
  let b := E (2 * u)
  let vB := SquareExtension.C SquareExtension.root
  let vQ := SquareExtension.root
  ⟨D, rectangleInitialPosition a b, rectangleInitialVelocity a b vB (E r * vB) 0 vQ,
    scalarsWithForce ((clearedScalarsAt u).map E) (D ^ 2)⟩

def zeroPRatioEvenRemainderAt (u r x : R) (n : ℕ) : R :=
  let a := zeroPRatioInputsAt u r x
  (computeClearedInertia a.denominator a.position a.velocity a.scalars n).constant.constant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
theorem zeroPRatioEvenRemainder_evaluate (u r x : R) (n : ℕ) :
    let e := eval₂RingHom (Int.castRingHom R) u
    let f := eval₂RingHom (eval₂RingHom e r) x
    f (zeroPRatioEvenRemainder n) = zeroPRatioEvenRemainderAt u r x n := by
  intro e f
  let q := zeroPRatioQSquareAt u r x
  let f₁ : SquareExtension RectangleSquaredLinearRing X →+* SquareExtension R x :=
    SquareExtension.map f (show f (X : RectangleSquaredLinearRing) = x from eval₂_X _ _)
  let F : ZeroPRatioCoefficientRing →+* TwoSquareRing x q :=
    SquareExtension.map f₁ (show f₁ (SquareExtension.C zeroPRatioQSquare) = SquareExtension.C q by
    rw [SquareExtension.map_C, zeroPRatioQSquareAt_eq])
  let E := twoSquareEmbed (X : RectangleSquaredLinearRing) zeroPRatioQSquare
  let A := E.comp zeroPRatioGeometry
  let T := twoSquareEmbed x q
  have hE (p : RectangleSquaredLinearRing) : F (E p) = T (f p) := by
    simp [F, f₁, E, T, twoSquareEmbed]
  have hA (p : RectangleParameterRing) : F (A p) = T (e p) := by
    rw [show A p = E (zeroPRatioGeometry p) from rfl, hE]
    congr 1
    simp [f, zeroPRatioGeometry]
  have hRatio : F (E zeroPRatioVariable) = T r := by
    rw [hE]
    congr 1
    simp [f, zeroPRatioVariable]
  have hD : e denominator = zeroPRatioDenominatorAt u := eval₂_denominator _ _
  have hSideA : e (1 - X ^ 2) = 1 - u ^ 2 := by simp [e]
  have hTwo : e 2 = 2 := by simp [e]
  have hX : e X = u := eval₂_X _ _
  have hScalars : (integerClearedScalars.map A).map F = (clearedScalarsAt u).map T := by
    change integerClearedScalars.map (F.comp A) = _
    rw [show F.comp A = T.comp e from RingHom.ext hA]
    change (integerClearedScalars.map e).map T = _
    rw [integerClearedScalars_eval₂]
  have hTable : F (zeroPRatioRemainder n) =
      let d := zeroPRatioInputsAt u r x
      computeClearedInertia d.denominator d.position d.velocity d.scalars n := by
    rw [zeroPRatioRemainder, clearedTableInertia_map]
    simp only [zeroPRatioInputsAt, computeClearedInertia_eq]
    change _ = (computeClearedTable (T (zeroPRatioDenominatorAt u)) _ _ _ n).toState.clearedInertiaCoefficient _ n
    dsimp only [A, E] at hA hScalars hRatio
    simp only [rectangleInitialPosition_map, rectangleInitialVelocity_map, scalarsWithForce_map, hScalars,
      map_pow, map_mul, map_zero, hA, hSideA, hTwo, hX, hD, hRatio, F, f₁, SquareExtension.map_C, SquareExtension.map_root]
    rfl
  exact congrArg (fun y : TwoSquareRing x q => y.constant.constant) hTable

end SaariVerification.NewtonianTrajectory.RectangleCertificate
