import SaariVerification.RectangleZeroPRatioEvaluation
import SaariVerification.SparseSquareExtension

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCoefficientState

variable {R : Type*} [CommRing R] [DecidableEq R]

abbrev SparseTwoSquare (p q : R) := SparseSquareExtension (SparseSquareExtension R p) (SparseSquareExtension.C q)

def sparseTwoSquareEmbed (p q : R) : R →+* SparseTwoSquare p q :=
  SparseSquareExtension.C.comp SparseSquareExtension.C

def sparseTwoSquareToDense (p q : R) : SparseTwoSquare p q →+* TwoSquareRing p q :=
  let e := SparseSquareExtension.toSquareExtension (R := R) (d := p)
  SparseSquareExtension.mapToSquareExtension e (show e (SparseSquareExtension.C q) = SquareExtension.C q from rfl)

structure ZeroPRatioSparseInputs (x q : R) where
  denominator : SparseTwoSquare x q
  position : RectanglePositionLayer (SparseTwoSquare x q)
  velocity : RectanglePositionLayer (SparseTwoSquare x q)
  scalars : RectangleCoefficientScalars (SparseTwoSquare x q)

def zeroPRatioSparseInputs (u r x q : R) : ZeroPRatioSparseInputs x q :=
  let E := sparseTwoSquareEmbed x q
  let D := zeroPRatioDenominatorAt u
  let a := E (1 - u ^ 2)
  let b := E (2 * u)
  let vB := SparseSquareExtension.C SparseSquareExtension.root
  let vQ := SparseSquareExtension.root
  let c := (scalarsWithForce (clearedScalarsAt u) (D ^ 2)).map E
  ⟨E D, rectangleInitialPosition a b, rectangleInitialVelocity a b vB (E r * vB) 0 vQ, c⟩

def zeroPRatioSparseRemainderAt (u r x : R) (n : ℕ) : R :=
  let data := zeroPRatioSparseInputs u r x (zeroPRatioQSquareAt u r x)
  (computeClearedInertia data.denominator data.position data.velocity data.scalars n).constant.constant

/-- Substitute a checked value for the squared mode before evaluating the recurrence. -/
theorem zeroPRatioSparseRemainderAt_eq_of_qSquare (u r x q : R) (n : ℕ) (hq : zeroPRatioQSquareAt u r x = q) :
    zeroPRatioSparseRemainderAt u r x n =
      let data := zeroPRatioSparseInputs u r x q
      (computeClearedInertia data.denominator data.position data.velocity data.scalars n).constant.constant := by
  subst q
  rfl

private theorem sparseTwoSquareToDense_embed (p q a : R) :
    sparseTwoSquareToDense p q (sparseTwoSquareEmbed p q a) = twoSquareEmbed p q a := rfl

private theorem sparseTwoSquareToDense_firstRoot (p q : R) :
    sparseTwoSquareToDense p q (SparseSquareExtension.C SparseSquareExtension.root) =
      SquareExtension.C SquareExtension.root := by
  unfold sparseTwoSquareToDense
  rw [SparseSquareExtension.mapToSquareExtension_C]
  rfl

private theorem sparseTwoSquareToDense_secondRoot (p q : R) :
    sparseTwoSquareToDense p q SparseSquareExtension.root = SquareExtension.root := by
  unfold sparseTwoSquareToDense
  rw [SparseSquareExtension.mapToSquareExtension_root]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem zeroPRatioSparseRemainderAt_eq (u r x : R) (n : ℕ) :
    zeroPRatioSparseRemainderAt u r x n = zeroPRatioEvenRemainderAt u r x n := by
  let q := zeroPRatioQSquareAt u r x
  let E := sparseTwoSquareEmbed x q
  let T := twoSquareEmbed x q
  let f := sparseTwoSquareToDense x q
  let D := E (zeroPRatioDenominatorAt u)
  let a := E (1 - u ^ 2)
  let b := E (2 * u)
  let vB : SparseTwoSquare x q := SparseSquareExtension.C SparseSquareExtension.root
  let vQ : SparseTwoSquare x q := SparseSquareExtension.root
  let c := (scalarsWithForce (clearedScalarsAt u) (zeroPRatioDenominatorAt u ^ 2)).map E
  let P := rectangleInitialPosition a b
  let V := rectangleInitialVelocity a b vB (E r * vB) 0 vQ
  let data := zeroPRatioInputsAt u r x
  have he (p : R) : f (E p) = T p := sparseTwoSquareToDense_embed x q p
  have hScalar : ((clearedScalarsAt u).map E).map f = (clearedScalarsAt u).map T := by
    change (clearedScalarsAt u).map (f.comp E) = _
    rw [show f.comp E = T from RingHom.ext he]
  have hP : (fun j i => f (P j i)) = data.position := by
    dsimp only [P, a, b, data, zeroPRatioInputsAt]
    rw [rectangleInitialPosition_map, he, he]
  have hB : f vB = SquareExtension.C SquareExtension.root := sparseTwoSquareToDense_firstRoot x q
  have hQ : f vQ = SquareExtension.root := sparseTwoSquareToDense_secondRoot x q
  have hV : (fun j i => f (V j i)) = data.velocity := by
    dsimp only [V, a, b, data, zeroPRatioInputsAt]
    rw [rectangleInitialVelocity_map, he, he, map_mul f, he, hB, map_zero, hQ]
  have hC : c.map f = data.scalars := by
    dsimp only [c, D, data, zeroPRatioInputsAt]
    simp only [scalarsWithForce_map, hScalar, map_pow, he]
    rfl
  have hD : f D = data.denominator := he _
  have h : f (computeClearedInertia D P V c n) =
      computeClearedInertia data.denominator data.position data.velocity data.scalars n := by
    simp only [computeClearedInertia_eq, clearedTableInertia_map, hD, hP, hV, hC]
  exact congrArg (fun s : TwoSquareRing x q => s.constant.constant) h

end SaariVerification.NewtonianTrajectory.RectangleCertificate
