import SaariVerification.ProjectiveVelocityForms

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]

private def pairPotentialDerivative (x y : ι → R) (w : ι × ι → R) (i j : ι) :
    MvPolynomial (VelocityIndex ι) R :=
  -(C (x i - x j) * (X (0, i) - X (0, j)) + C (y i - y j) * (X (1, i) - X (1, j))) *
    C (w (i, j) ^ 3)

omit [Fintype ι] [Algebra ℂ R] in
private theorem pairPotentialDerivative_homogeneous (x y : ι → R) (w : ι × ι → R) (i j : ι) :
    (pairPotentialDerivative x y w i j).IsHomogeneous 1 := by
  unfold pairPotentialDerivative
  rw [mul_comm]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.neg
  apply IsHomogeneous.add
  · exact ((isHomogeneous_X R (0, i)).sub (isHomogeneous_X R (0, j))).C_mul (x i - x j)
  · exact ((isHomogeneous_X R (1, i)).sub (isHomogeneous_X R (1, j))).C_mul (y i - y j)

set_option maxHeartbeats 2000000 in
private theorem shapeVelocitySubstitution_first (x y : ι → R) (w : ι × ι → R)
    (uInv : R) (twoU : ℂ) :
    shapeVelocitySubstitution x y w uInv
      (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) 1) =
        ∑ i, ∑ j, pairPotentialDerivative x y w i j := by
  unfold lieJet
  rw [Function.iterate_one]
  have hC : lieDerivative (scaledPhaseVectorField (ι := ι)) (C twoU) = 0 := by simp
  rw [scaledPotentialObservable_coordinates]
  simp only [map_sub, map_sum, hC, sub_zero, lieDerivative_X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [scaledPhaseVectorField_reciprocal]
  simp only [map_mul, map_neg, map_add, map_sub, map_pow, shapeVelocitySubstitution, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons,
    pairPotentialDerivative]
  rfl

/-- The first potential Lie jet evaluated at a Cartesian phase point.
The force multiplier does not enter this jet. -/
theorem aeval_first_potential_lieJet (s : ScaledPhaseIndex ι → ℂ) (U : ℂ) :
    aeval s (lieJet scaledPhaseVectorField (scaledPotentialObservable U) 1) =
      ∑ i, ∑ j, -((s (some (.inl (0, i))) - s (some (.inl (0, j)))) *
          (s (some (.inl (2, i))) - s (some (.inl (2, j)))) +
        (s (some (.inl (1, i))) - s (some (.inl (1, j)))) *
          (s (some (.inl (3, i))) - s (some (.inl (3, j))))) *
        s (some (.inr (i, j))) ^ 3 := by
  unfold lieJet
  rw [Function.iterate_one, scaledPotentialObservable_coordinates]
  have hC : lieDerivative (scaledPhaseVectorField (ι := ι)) (C U) = 0 := by simp
  simp only [map_sub, map_sum, hC, sub_zero, lieDerivative_X, scaledPhaseVectorField_reciprocal,
    map_mul, map_neg, map_add, map_pow, aeval_X]

/-- The first potential test is the ordered pair sum of the bilinear
relative radial velocities weighted by inverse cubes. -/
theorem eval₂_projectiveShapeVelocityTest_first
    {S : Type*} [CommRing S] (g : R →+* S) (v : VelocityIndex ι → S)
    (x y : ι → R) (w : ι × ι → R) (uInv : R) (twoU : ℂ)
    {N : ℕ} (hN : 0 < N) :
    eval₂ g v (projectiveShapeVelocityTest x y w uInv twoU (some (.inr (⟨1, by omega⟩ : Fin (N + 1))))) =
      ∑ i, ∑ j, -((g (x i) - g (x j)) * (v (0, i) - v (0, j)) +
        (g (y i) - g (y j)) * (v (1, i) - v (1, j))) * (g (w (i, j))) ^ 3 := by
  change eval₂ g v (homogeneousComponent 1 (shapeVelocitySubstitution x y w uInv
    (lieJet scaledPhaseVectorField (scaledPotentialObservable twoU) 1))) = _
  rw [shapeVelocitySubstitution_first]
  have hHom : (∑ i, ∑ j, pairPotentialDerivative x y w i j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    apply IsHomogeneous.sum
    intro j _
    exact pairPotentialDerivative_homogeneous x y w i j
  rw [homogeneousComponent_of_mem hHom, if_pos rfl]
  simp only [eval₂_sum, pairPotentialDerivative, eval₂_add, eval₂_sub, eval₂_mul, eval₂_neg, eval₂_C,
    eval₂_X, eval₂_pow, map_sub, map_pow]

end

end SaariVerification.NewtonianTrajectory
