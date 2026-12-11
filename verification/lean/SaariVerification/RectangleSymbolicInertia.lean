import SaariVerification.RectangleCoefficientTable
import SaariVerification.RectangleVelocityReduction

namespace SaariVerification.NewtonianTrajectory

open MvPolynomial
open RectangleCoefficientState RectangleCoefficientScalars

/-- Cartesian initial positions at the four corners. -/
def rectangleInitialPosition {R : Type*} [Neg R] (a b : R) : RectanglePositionLayer R :=
  ![rectangleX a, rectangleY b]

/-- Cartesian velocities in the four modes left by the linear tests. -/
def rectangleInitialVelocity {R : Type*} [CommRing R] (a b B C P Q : R) : RectanglePositionLayer R :=
  ![fun i => B * rectangleY b i + P * rectangleSign i,
    fun i => C * rectangleX a i + Q * rectangleSign i]

noncomputable section

/-- The exact inertia coefficient as a polynomial in the velocity
modes B, C, P and Q. Its coefficients are computed in the supplied field,
so the same construction applies to rational functions and finite fields. -/
def rectangleInertiaPolynomial {K : Type*} [Field K] (a b d : K) (n : ℕ) :
    MvPolynomial (Fin 4) K :=
  let p : RectanglePositionLayer (MvPolynomial (Fin 4) K) := rectangleInitialPosition (C a) (C b)
  let v : RectanglePositionLayer (MvPolynomial (Fin 4) K) :=
    rectangleInitialVelocity (C a) (C b) (X 0) (X 1) (X 2) (X 3)
  let r (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j)
  let c := (ofDistances r).map (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K)
  (computeTable p v c n).toState.inertiaCoefficient n

/-- Evaluating the symbolic velocity polynomial gives the same
coefficient as computing from the evaluated Cartesian velocities. -/
theorem eval_rectangleInertiaPolynomial {K : Type*} [Field K] (a b d : K)
    (v : Fin 4 → K) (n : ℕ) :
    eval v (rectangleInertiaPolynomial a b d n) =
      (compute (rectangleInitialPosition a b)
        (rectangleInitialVelocity a b (v 0) (v 1) (v 2) (v 3))
        (ofDistances (fun i j => rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j))) n).inertiaCoefficient n := by
  let f : MvPolynomial (Fin 4) K →+* K := eval₂Hom (RingHom.id K) v
  let r (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j)
  let p : RectanglePositionLayer (MvPolynomial (Fin 4) K) := rectangleInitialPosition (C a) (C b)
  let w : RectanglePositionLayer (MvPolynomial (Fin 4) K) :=
    rectangleInitialVelocity (C a) (C b) (X 0) (X 1) (X 2) (X 3)
  let c := ofDistances r
  change f ((computeTable p w (c.map MvPolynomial.C) n).toState.inertiaCoefficient n) = _
  rw [computeTable_toState, inertiaCoefficient_map, compute_map]
  have hP : (fun j i => f (p j i)) = rectangleInitialPosition a b := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [f, p, rectangleInitialPosition, rectangleX, rectangleY]
  have hW : (fun j i => f (w j i)) =
      rectangleInitialVelocity a b (v 0) (v 1) (v 2) (v 3) := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [f, w, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign]
  have hc : (c.map MvPolynomial.C).map f = c := by
    cases c
    simp only [RectangleCoefficientScalars.map, f, eval₂Hom_C, RingHom.id_apply]
  rw [hP, hW, hc]

/-- The rational half-side parameter used in the rectangle certificates. -/
def rationalRectangleInertiaPolynomial {K : Type*} [Field K] (t : K) (n : ℕ) :
    MvPolynomial (Fin 4) K :=
  rectangleInertiaPolynomial (1 - t ^ 2) (2 * t) (1 + t ^ 2) n

/-- Under Newtonian similarity, the linear modes scale by the time
factor and the two other modes also pick up the position scale. -/
def rectangleSimilarVelocity {K : Type*} [Mul K] (scale τ : K) (v : Fin 4 → K) : Fin 4 → K :=
  ![τ * v 0, τ * v 1, scale * τ * v 2, scale * τ * v 3]

theorem eval_rectangleInertiaPolynomial_similarity {K : Type*} [Field K] (a b d : K)
    (scale τ : K) (hScale : scale ≠ 0) (hτ : τ ^ 2 = scale⁻¹ ^ 3) (v : Fin 4 → K) (n : ℕ) :
    eval (rectangleSimilarVelocity scale τ v) (rectangleInertiaPolynomial (scale * a) (scale * b) (scale * d) n) =
      scale ^ 2 * τ ^ n * eval v (rectangleInertiaPolynomial a b d n) := by
  rw [eval_rectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
  let v' := rectangleSimilarVelocity scale τ v
  have hP : rectangleInitialPosition (scale * a) (scale * b) =
      fun j i => scale * rectangleInitialPosition a b j i := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [rectangleInitialPosition, rectangleX, rectangleY]
  have hV : rectangleInitialVelocity (scale * a) (scale * b) (v' 0) (v' 1) (v' 2) (v' 3) =
      fun j i => scale * τ * rectangleInitialVelocity a b (v 0) (v 1) (v 2) (v 3) j i := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [v', rectangleSimilarVelocity, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign] <;>
      ring
  have hR : (fun i j : Fin 4 => rectangleReciprocal (2 * (scale * a)) (2 * (scale * b)) (2 * (scale * d)) (i, j)) =
      fun i j => scale * rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal] <;> ring
  change (compute (rectangleInitialPosition (scale * a) (scale * b))
    (rectangleInitialVelocity (scale * a) (scale * b) (v' 0) (v' 1) (v' 2) (v' 3))
    (ofDistances (fun i j => rectangleReciprocal (2 * (scale * a)) (2 * (scale * b)) (2 * (scale * d)) (i, j))) n
    ).inertiaCoefficient n = _
  rw [hP, hV, hR]
  exact inertiaCoefficient_compute_similarity _ _ _ _ _ hScale hτ _

end

end SaariVerification.NewtonianTrajectory
