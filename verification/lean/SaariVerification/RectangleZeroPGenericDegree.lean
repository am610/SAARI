import SaariVerification.RectangleZeroPGenericScaled
import SaariVerification.RectangleClearedDegreeBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState RectangleCoefficientScalars

noncomputable section

private def ratioDegree : CoefficientDegreeBounds RectangleVelocityRatioRing where
  holds n p := p.natDegree ≤ n
  mono h hx := hx.trans h
  zero := by simp
  one := by simp
  add := natDegree_add_le_of_degree_le
  neg := by intro n p hp; rwa [natDegree_neg]
  mul := fun hp hq => natDegree_mul_le.trans (Nat.add_le_add hp hq)

private def constantRootDegree {R : Type*} [CommRing R] (B : CoefficientDegreeBounds R)
    (p : R) (hp : B.holds 0 p) : CoefficientDegreeBounds (SquareExtension R p) where
  holds n x := B.holds n x.constant ∧ B.holds n x.linear
  mono h hx := ⟨B.mono h hx.1, B.mono h hx.2⟩
  zero := ⟨B.zero, B.zero⟩
  one := ⟨B.one, B.zero⟩
  add hx hy := ⟨B.add hx.1 hy.1, B.add hx.2 hy.2⟩
  neg hx := ⟨B.neg hx.1, B.neg hx.2⟩
  mul hx hy := by
    constructor
    · apply B.add (B.mul hx.1 hy.1)
      exact B.mul (by simpa only [Nat.zero_add] using B.mul hp hx.2) hy.2
    · exact B.add (B.mul hx.1 hy.2) (B.mul hx.2 hy.1)

private theorem constantDegree (p : RectangleParameterRing) : ratioDegree.holds 0 (C p) :=
  (natDegree_C p).le

private theorem ratioVariableDegree : ratioDegree.holds 1 X := natDegree_X_le

private theorem genericDenominatorDegree : ratioDegree.holds 2 zeroPGenericDenominator := by
  unfold zeroPGenericDenominator zeroPRatioQuadratic
  have h₁ : ratioDegree.holds 1 (C zeroPRatioMiddle * X) := ratioDegree.mul (constantDegree _) ratioVariableDegree
  have h₂ : ratioDegree.holds 2 (C zeroPRatioFirst * X ^ 2) := by
    rw [pow_two]
    exact ratioDegree.mul (constantDegree _) (ratioDegree.mul ratioVariableDegree ratioVariableDegree)
  exact ratioDegree.mul (constantDegree _)
    (ratioDegree.add (ratioDegree.add h₂ (ratioDegree.mono (by decide) h₁))
      (ratioDegree.mono (by decide) (constantDegree _)))

private theorem genericQSquareDegree : ratioDegree.holds 2 zeroPGenericScaledQSquare := by
  let a := C (1 - X ^ 2 : ℤ[X])
  let b := C (2 * X : ℤ[X])
  have ha : ratioDegree.holds 0 a := constantDegree _
  have hb : ratioDegree.holds 0 b := constantDegree _
  have hXX : ratioDegree.holds 2 ((X : RectangleVelocityRatioRing) ^ 2) := by
    rw [pow_two]
    exact ratioDegree.mul ratioVariableDegree ratioVariableDegree
  have hSum : ratioDegree.holds 2 (b ^ 2 + a ^ 2 * X ^ 2) :=
    ratioDegree.add (ratioDegree.mono (by decide) (ratioDegree.pow_zeroDegree hb 2))
      (ratioDegree.mul (ratioDegree.pow_zeroDegree ha 2) hXX)
  have hN : ratioDegree.holds 0 zeroPGenericNumerator := constantDegree _
  exact ratioDegree.sub (ratioDegree.mul (constantDegree _) genericDenominatorDegree) (ratioDegree.mul hSum hN)

private def linearRootDegree : CoefficientDegreeBounds (SquareExtension RectangleVelocityRatioRing zeroPGenericNumerator) :=
  constantRootDegree ratioDegree zeroPGenericNumerator (constantDegree _)

private theorem extendedQSquareDegree : linearRootDegree.holds 2 (SquareExtension.C zeroPGenericScaledQSquare) :=
  ⟨genericQSquareDegree, ratioDegree.zero_le 2⟩

private def genericDegree : CoefficientDegreeBounds GenericZeroPRing :=
  linearRootDegree.squareExtension (SquareExtension.C zeroPGenericScaledQSquare) extendedQSquareDegree

private theorem genericEmbedDegree (n : ℕ) (p : RectangleVelocityRatioRing) (hp : ratioDegree.holds n p) :
    genericDegree.holds n (twoSquareEmbed zeroPGenericNumerator zeroPGenericScaledQSquare p) :=
  linearRootDegree.squareExtension_C _ _ ⟨hp, ratioDegree.zero_le n⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 390000 in
theorem zeroPGenericScaledEvenRemainder_natDegree (n : ℕ) : (zeroPGenericScaledEvenRemainder n).natDegree ≤ n := by
  let E : RectangleVelocityRatioRing →+* GenericZeroPRing := twoSquareEmbed _ _
  let A : RectangleParameterRing →+* GenericZeroPRing := E.comp C
  let a := A (1 - X ^ 2)
  let b := A (2 * X)
  let D := A denominator
  let B : GenericZeroPRing := SquareExtension.C SquareExtension.root
  let Q : GenericZeroPRing := SquareExtension.root
  let F := D ^ 2 * E zeroPGenericDenominator
  let c := scalarsWithForce (integerClearedScalars.map A) F
  have hA (p : RectangleParameterRing) : genericDegree.holds 0 (A p) :=
    genericEmbedDegree 0 _ (constantDegree p)
  have hD : genericDegree.holds 0 D := hA _
  have ha : genericDegree.holds 0 a := hA _
  have hb : genericDegree.holds 0 b := hA _
  have hB : genericDegree.holds 0 B :=
    linearRootDegree.squareExtension_C _ extendedQSquareDegree ⟨ratioDegree.zero, ratioDegree.one⟩
  have hQ : genericDegree.holds 1 Q := linearRootDegree.squareExtension_root _ extendedQSquareDegree
  have hF : genericDegree.holds 2 F :=
    genericDegree.mul (genericDegree.pow_zeroDegree hD 2) (genericEmbedDegree _ _ genericDenominatorDegree)
  have hX (i : Fin 4) : genericDegree.holds 0 (rectangleX a i) := by
    fin_cases i <;> first | exact ha | exact genericDegree.neg ha
  have hY (i : Fin 4) : genericDegree.holds 0 (rectangleY b i) := by
    fin_cases i <;> first | exact hb | exact genericDegree.neg hb
  have hSign (i : Fin 4) : genericDegree.holds 0 (rectangleSign (R := GenericZeroPRing) i) := by
    fin_cases i <;> first | exact genericDegree.one | exact genericDegree.neg genericDegree.one
  have hPos (j : Fin 2) (i : Fin 4) : genericDegree.holds 0 (rectangleInitialPosition a b j i) := by
    fin_cases j <;> first | exact hX i | exact hY i
  have hVel (j : Fin 2) (i : Fin 4) : genericDegree.holds 1 (rectangleInitialVelocity a b B (E X * B) 0 Q j i) := by
    fin_cases j
    · change genericDegree.holds 1 (B * rectangleY b i + 0 * rectangleSign i)
      rw [zero_mul, add_zero]
      exact genericDegree.mono (Nat.zero_le _) (genericDegree.mul hB (hY i))
    · change genericDegree.holds 1 ((E X * B) * rectangleX a i + Q * rectangleSign i)
      exact genericDegree.add
        (genericDegree.mul (genericDegree.mul (genericEmbedDegree _ _ ratioVariableDegree) hB) (hX i))
        (genericDegree.mul hQ (hSign i))
  have hInitial (i j : Fin 4) : genericDegree.holds 2 (c.initialInverseCube i j) :=
    genericDegree.mul hF (hA _)
  have h : genericDegree.holds n (zeroPGenericScaledRemainder n) :=
    clearedInertiaCoefficient_timeDegree genericDegree D hD _ _ c hPos hVel hInitial
      (hA _) (fun _ => hA _) (fun _ _ _ => hA _) n
  exact h.1.1

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
