import SaariVerification.RectangleClearedRecurrence
import SaariVerification.RectangleZeroPSparseReplay

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem clearedNextInverseCube_diag (D : R) (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (n : ℕ) (i : Fin 4) : J.clearedNextInverseCube D c n i i = 0 := by
  simp only [clearedNextInverseCube, eq_self, if_true]

theorem clearedDistanceSquare_comm (D : R) (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    J.clearedDistanceSquare D n i j = J.clearedDistanceSquare D n j i := by
  unfold clearedDistanceSquare
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The next reciprocal-cube row preserves symmetry in the edge indices. -/
theorem clearedNextInverseCube_comm (D : R) (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (n : ℕ) (i j : Fin 4) (hc : c.inverseCubeStep n i j = c.inverseCubeStep n j i)
    (hJ : ∀ k ≤ n, J.inverseCube k i j = J.inverseCube k j i) :
    J.clearedNextInverseCube D c n i j = J.clearedNextInverseCube D c n j i := by
  by_cases h : i = j
  · subst j
    rfl
  have hsum : (∑ k ∈ Finset.range (n + 1), (((n : R) + 1) * D + ((k : R) + 1) * c.half) *
      J.clearedDistanceSquare D (k + 1) i j * J.inverseCube (n - k) i j) =
    ∑ k ∈ Finset.range (n + 1), (((n : R) + 1) * D + ((k : R) + 1) * c.half) *
      J.clearedDistanceSquare D (k + 1) j i * J.inverseCube (n - k) j i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [clearedDistanceSquare_comm D J (k + 1) i j, hJ _ (Nat.sub_le _ _)]
  simp only [clearedNextInverseCube, h, Ne.symm h, if_false, hc, hsum]

end SaariVerification.RectangleCoefficientState

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

theorem zeroPRatioSparseInputs_cubeStep_comm {R : Type*} [CommRing R] [DecidableEq R]
    (u r x q : R) (n : ℕ) (i j : Fin 4) :
    (zeroPRatioSparseInputs u r x q).scalars.inverseCubeStep n i j =
      (zeroPRatioSparseInputs u r x q).scalars.inverseCubeStep n j i := by
  have h (h k g : R) : rectangleReciprocal h k g (i, j) = rectangleReciprocal h k g (j, i) := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [zeroPRatioSparseInputs, RectangleCoefficientState.scalarsWithForce,
    RectangleCoefficientScalars.map, clearedScalarsAt, h]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
