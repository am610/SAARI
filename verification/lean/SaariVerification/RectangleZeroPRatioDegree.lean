import SaariVerification.RectangleZeroPRatioRecurrence
import SaariVerification.RectangleClearedDegreeBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

noncomputable section

private abbrev baseDegree : CoefficientDegreeBounds RectangleSquaredLinearRing :=
  CoefficientDegreeBounds.squaredVariable

private theorem geometry_degree (p : RectangleParameterRing) : baseDegree.holds 0 (zeroPRatioGeometry p) := by
  change 2 * (C (C p) : RectangleSquaredLinearRing).natDegree ≤ 0
  simp

private theorem ratio_degree : baseDegree.holds 0 zeroPRatioVariable := by
  change 2 * (C (X : RectangleVelocityRatioRing) : RectangleSquaredLinearRing).natDegree ≤ 0
  simp

private theorem square_degree : baseDegree.holds 2 (X : RectangleSquaredLinearRing) := by
  change 2 * (X : RectangleSquaredLinearRing).natDegree ≤ 2
  simp

private theorem otherSquare_degree : baseDegree.holds 2 zeroPRatioQSquare := by
  unfold zeroPRatioQSquare
  apply baseDegree.sub (baseDegree.mono (by decide) (geometry_degree _))
  have ha := baseDegree.pow_zeroDegree (geometry_degree (1 - X ^ 2)) 2
  have hb := baseDegree.pow_zeroDegree (geometry_degree (2 * X)) 2
  have hRatio := baseDegree.pow_zeroDegree ratio_degree 2
  exact baseDegree.mul (baseDegree.add hb (baseDegree.mul ha hRatio)) square_degree

private def firstDegree : CoefficientDegreeBounds (SquareExtension RectangleSquaredLinearRing X) :=
  baseDegree.squareExtension X square_degree

private theorem otherRelation_degree : firstDegree.holds 2 (SquareExtension.C zeroPRatioQSquare) :=
  baseDegree.squareExtension_C X square_degree otherSquare_degree

private def velocityDegree : CoefficientDegreeBounds ZeroPRatioCoefficientRing :=
  firstDegree.squareExtension (SquareExtension.C zeroPRatioQSquare) otherRelation_degree

private theorem embed_degree (p : RectangleSquaredLinearRing) (h : baseDegree.holds 0 p) :
    velocityDegree.holds 0 (twoSquareEmbed X zeroPRatioQSquare p) :=
  firstDegree.squareExtension_C _ otherRelation_degree (baseDegree.squareExtension_C X square_degree h)

private theorem rectanglePosition_degree {R : Type*} [CommRing R] (M : CoefficientDegreeBounds R) (a b : R)
    (ha : M.holds 0 a) (hb : M.holds 0 b) (j : Fin 2) (i : Fin 4) :
    M.holds 0 (rectangleInitialPosition a b j i) := by
  fin_cases j <;> fin_cases i <;>
    first | exact ha | exact hb | exact M.neg ha | exact M.neg hb

private theorem rectangleVelocity_degree {R : Type*} [CommRing R] (M : CoefficientDegreeBounds R) (a b B C₀ Q : R)
    (ha : M.holds 0 a) (hb : M.holds 0 b) (hB : M.holds 1 B) (hC : M.holds 1 C₀)
    (hQ : M.holds 1 Q) (j : Fin 2) (i : Fin 4) :
    M.holds 1 (rectangleInitialVelocity a b B C₀ 0 Q j i) := by
  have hA : M.holds 0 (rectangleX a i) := rectanglePosition_degree M a b ha hb 0 i
  have hB₀ : M.holds 0 (rectangleY b i) := rectanglePosition_degree M a b ha hb 1 i
  have hSign : M.holds 0 (rectangleSign i) := by
    fin_cases i <;> first | exact M.one | exact M.neg M.one
  fin_cases j
  · change M.holds 1 (B * rectangleY b i + 0 * rectangleSign i)
    rw [zero_mul, add_zero]
    exact M.mul hB hB₀
  · change M.holds 1 (C₀ * rectangleX a i + Q * rectangleSign i)
    exact M.add (M.mul hC hA) (M.mul hQ hSign)

set_option maxHeartbeats 600000 in
/-- The order-six and order-eight tests have degrees at most two and
three respectively in the rescaled squared linear velocity. -/
theorem zeroPRatioEvenRemainder_degree_le (n : ℕ) (hn : 3 ≤ n) :
    (zeroPRatioEvenRemainder n).natDegree ≤ (n - 2) / 2 := by
  let M := velocityDegree
  let E : RectangleSquaredLinearRing →+* ZeroPRatioCoefficientRing := twoSquareEmbed _ _
  let A := E.comp zeroPRatioGeometry
  let a := A (1 - X ^ 2)
  let b := A (2 * X)
  let D := A denominator
  let vB : ZeroPRatioCoefficientRing := SquareExtension.C SquareExtension.root
  let vQ : ZeroPRatioCoefficientRing := SquareExtension.root
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b vB (E zeroPRatioVariable * vB) 0 vQ
  let c := scalarsWithForce (integerClearedScalars.map A) (D ^ 2)
  have hA (p : RectangleParameterRing) : M.holds 0 (A p) := embed_degree _ (geometry_degree p)
  have hD : M.holds 0 D := hA denominator
  have hB : M.holds 1 vB :=
    firstDegree.squareExtension_C _ otherRelation_degree (baseDegree.squareExtension_root X square_degree)
  have hQ : M.holds 1 vQ := firstDegree.squareExtension_root _ otherRelation_degree
  have hRatio : M.holds 0 (E zeroPRatioVariable) := embed_degree _ ratio_degree
  have hC : M.holds 1 (E zeroPRatioVariable * vB) := M.mul hRatio hB
  have hPos : ∀ j i, M.holds 0 (x j i) := rectanglePosition_degree M a b (hA _) (hA _)
  have hVel : ∀ j i, M.holds 1 (v j i) := rectangleVelocity_degree M a b vB _ vQ (hA _) (hA _) hB hC hQ
  have hInit (i j : Fin 4) : M.holds 0 (c.initialInverseCube i j) :=
    M.mul (M.pow_zeroDegree hD 2) (hA (integerClearedScalars.initialInverseCube i j))
  have hHalf : M.holds 0 c.half := hA integerClearedScalars.half
  have hStep (n : ℕ) : M.holds 0 (c.positionStep n) := hA (integerClearedScalars.positionStep n)
  have hCube (n : ℕ) (i j : Fin 4) : M.holds 0 (c.inverseCubeStep n i j) :=
    hA (integerClearedScalars.inverseCubeStep n i j)
  have h := clearedInertiaCoefficient_degree M D hD x v c hPos hVel hInit hHalf hStep hCube n hn
  change M.holds (n - 2) (zeroPRatioRemainder n) at h
  have h₁ : firstDegree.holds (n - 2) (zeroPRatioRemainder n).constant := h.1
  have h₀ : 2 * (zeroPRatioEvenRemainder n).natDegree ≤ n - 2 := h₁.1
  omega

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
