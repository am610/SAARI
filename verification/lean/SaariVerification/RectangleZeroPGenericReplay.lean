import SaariVerification.RectangleZeroPGenericScaled

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState RectangleCoefficientScalars

variable {R : Type*} [CommRing R]

/-- Replay the fraction-free recurrence directly in a coefficient ring. -/
def zeroPGenericScaledAt (u r x q δ : R) (n : ℕ) : R :=
  let E := twoSquareEmbed x q
  let D := E (zeroPRatioDenominatorAt u)
  let a := E (1 - u ^ 2)
  let b := E (2 * u)
  let vB := SquareExtension.C SquareExtension.root
  let vQ := SquareExtension.root
  let c := scalarsWithForce ((clearedScalarsAt u).map E) (D ^ 2 * E δ)
  (computeClearedInertia D (rectangleInitialPosition a b)
    (rectangleInitialVelocity a b vB (E r * vB) 0 vQ) c n).constant.constant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem zeroPGenericScaledEvenRemainder_evaluate (u r : R) (n : ℕ) :
    let e := eval₂RingHom (Int.castRingHom R) u
    let f := eval₂RingHom e r
    f (zeroPGenericScaledEvenRemainder n) =
      zeroPGenericScaledAt u r (f zeroPGenericNumerator) (f zeroPGenericScaledQSquare)
        (f zeroPGenericDenominator) n := by
  intro e f
  let x := f zeroPGenericNumerator
  let q := f zeroPGenericScaledQSquare
  let δ := f zeroPGenericDenominator
  let f₁ : SquareExtension RectangleVelocityRatioRing zeroPGenericNumerator →+* SquareExtension R x :=
    SquareExtension.map f rfl
  let F : GenericZeroPRing →+* TwoSquareRing x q :=
    SquareExtension.map f₁ (SquareExtension.map_C f rfl _)
  let E := twoSquareEmbed zeroPGenericNumerator zeroPGenericScaledQSquare
  let A : RectangleParameterRing →+* GenericZeroPRing := E.comp C
  let T := twoSquareEmbed x q
  have hE (p : RectangleVelocityRatioRing) : F (E p) = T (f p) := by
    simp only [F, f₁, E, T, twoSquareEmbed, RingHom.comp_apply, SquareExtension.map_C]
  have hA (p : RectangleParameterRing) : F (A p) = T (e p) := by
    rw [show A p = E (C p) from rfl, hE]
    exact congrArg T (eval₂_C e r)
  have hRatio : F (E X) = T r := (hE X).trans (congrArg T (eval₂_X e r))
  have hD : e denominator = zeroPRatioDenominatorAt u := eval₂_denominator _ _
  have hSideA : e (1 - X ^ 2) = 1 - u ^ 2 := by simp [e]
  have hSideB : e (2 * X) = 2 * u := by simp [e, eval₂_mul]
  have hTwo : e 2 = 2 := by simp [e]
  have hX : e X = u := eval₂_X _ _
  have hScalars : (integerClearedScalars.map A).map F = (clearedScalarsAt u).map T := by
    change integerClearedScalars.map (F.comp A) = _
    rw [show F.comp A = T.comp e from RingHom.ext hA]
    change (integerClearedScalars.map e).map T = _
    rw [integerClearedScalars_eval₂]
  have hTable : F (zeroPGenericScaledRemainder n) =
      let D := T (zeroPRatioDenominatorAt u)
      let a := T (1 - u ^ 2)
      let b := T (2 * u)
      let vB := SquareExtension.C SquareExtension.root
      let vQ := SquareExtension.root
      let c := scalarsWithForce ((clearedScalarsAt u).map T) (D ^ 2 * T δ)
      computeClearedInertia D (rectangleInitialPosition a b)
        (rectangleInitialVelocity a b vB (T r * vB) 0 vQ) c n := by
    rw [zeroPGenericScaledRemainder, clearedTableInertia_map, computeClearedInertia_eq]
    dsimp only [A, E] at hA hScalars hRatio
    have hDen : F (E zeroPGenericDenominator) = T δ := hE _
    dsimp only [E] at hDen
    simp only [rectangleInitialPosition_map, rectangleInitialVelocity_map, scalarsWithForce_map, hScalars,
      map_pow, map_mul, map_zero, hA, hSideA, hSideB, hTwo, hX, hD, hRatio, hDen,
      F, f₁, SquareExtension.map_C, SquareExtension.map_root]
  exact congrArg (fun y : TwoSquareRing x q => y.constant.constant) hTable

end SaariVerification.NewtonianTrajectory.RectangleCertificate
