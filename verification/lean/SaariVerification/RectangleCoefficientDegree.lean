import SaariVerification.RectangleCoefficientRecurrence
import Mathlib.Algebra.MvPolynomial.CommRing

namespace SaariVerification.RectangleCoefficientState

open MvPolynomial
open scoped BigOperators

variable {σ R : Type*} [CommRing R]

private def positionDegree (n : ℕ) : ℕ := if n = 1 then 1 else n - 2

private theorem positionDegree_le (n : ℕ) : positionDegree n ≤ n := by
  unfold positionDegree
  split_ifs <;> omega

private theorem totalDegree_distanceSquare_le (J : RectangleCoefficientState (MvPolynomial σ R))
    (hX : ∀ k a i, (J.position k a i).totalDegree ≤ positionDegree k) (n : ℕ) (i j : Fin 4) :
    (J.distanceSquare n i j).totalDegree ≤ n := by
  unfold distanceSquare
  apply totalDegree_finsetSum_le
  intro k hk
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  have h (l : ℕ) : (J.position l a i - J.position l a j).totalDegree ≤ l :=
    (totalDegree_sub _ _).trans (max_le ((hX l a i).trans (positionDegree_le l))
      ((hX l a j).trans (positionDegree_le l)))
  have hk' := Finset.mem_range.mp hk
  exact (Nat.add_le_add (h k) (h (n - k))).trans (by omega)

private theorem totalDegree_nextPosition_le
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState (MvPolynomial σ R))
    (hX : ∀ k a i, (J.position k a i).totalDegree ≤ positionDegree k)
    (hW : ∀ k i j, (J.inverseCube k i j).totalDegree ≤ k) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    (J.nextPosition (c.map C) n a i).totalDegree ≤ n := by
  unfold nextPosition
  apply (totalDegree_mul _ _).trans
  rw [show (c.map (C : R →+* MvPolynomial σ R)).positionStep n = C (c.positionStep n) from rfl,
    totalDegree_C, add_zero]
  apply totalDegree_finsetSum_le
  intro j _
  apply totalDegree_finsetSum_le
  intro k hk
  apply (totalDegree_mul _ _).trans
  have hDiff : (J.position k a j - J.position k a i).totalDegree ≤ k :=
    (totalDegree_sub _ _).trans ((max_le (hX k a j) (hX k a i)).trans (positionDegree_le k))
  have hk' := Finset.mem_range.mp hk
  exact (Nat.add_le_add hDiff (hW (n - k) i j)).trans (by omega)

private theorem totalDegree_nextInverseCube_le
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState (MvPolynomial σ R))
    (hX : ∀ k a i, (J.position k a i).totalDegree ≤ positionDegree k)
    (hW : ∀ k i j, (J.inverseCube k i j).totalDegree ≤ k) (n : ℕ) (i j : Fin 4) :
    (J.nextInverseCube (c.map C) n i j).totalDegree ≤ n + 1 := by
  unfold nextInverseCube
  split_ifs
  · rw [totalDegree_zero]; exact Nat.zero_le _
  apply (totalDegree_mul _ _).trans
  rw [show (c.map (C : R →+* MvPolynomial σ R)).inverseCubeStep n i j = C (c.inverseCubeStep n i j) from rfl,
    totalDegree_C, add_zero, totalDegree_neg]
  apply totalDegree_finsetSum_le
  intro k hk
  apply (totalDegree_mul _ _).trans
  have hLead : (((n : MvPolynomial σ R) + 1) + ((k : MvPolynomial σ R) + 1) * (c.map C).half).totalDegree = 0 := by
    have h : (((n : MvPolynomial σ R) + 1) + ((k : MvPolynomial σ R) + 1) * (c.map C).half) =
        C (((n : R) + 1) + ((k : R) + 1) * c.half) := by
      simp [RectangleCoefficientScalars.map]
    rw [h, totalDegree_C]
  have hDist := (totalDegree_mul (((n : MvPolynomial σ R) + 1) + ((k : MvPolynomial σ R) + 1) * (c.map C).half)
    (J.distanceSquare (k + 1) i j)).trans (Nat.add_le_add (le_of_eq hLead) (totalDegree_distanceSquare_le J hX _ _ _))
  have hk' := Finset.mem_range.mp hk
  exact (Nat.add_le_add hDist (hW (n - k) i j)).trans (by omega)

private theorem compute_totalDegree (x v : RectanglePositionLayer (MvPolynomial σ R))
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, (x a i).totalDegree = 0)
    (hV : ∀ a i, (v a i).totalDegree ≤ 1) (n : ℕ) :
    let J := compute x v (c.map C) n
    (∀ k a i, (J.position k a i).totalDegree ≤ positionDegree k) ∧
      (∀ k i j, (J.inverseCube k i j).totalDegree ≤ k) := by
  induction n with
  | zero =>
    constructor
    · intro k a i
      rw [compute_zero_position]
      split_ifs with h₀ h₁
      · subst k
        simpa [positionDegree] using hX a i
      · subst k
        simpa [positionDegree] using hV a i
      · simp [totalDegree_zero]
    · intro k i j
      simp [compute_zero_inverseCube, apply_ite totalDegree, RectangleCoefficientScalars.map]
  | succ n ih =>
    obtain ⟨hPos, hCube⟩ := ih
    constructor
    · intro k a i
      rw [compute_succ_position]
      split_ifs with hk
      · subst k
        have he : positionDegree (n + 2) = n := by unfold positionDegree; split_ifs <;> omega
        rw [he]
        exact totalDegree_nextPosition_le c _ hPos hCube _ _ _
      · exact hPos k a i
    · intro k i j
      rw [compute_succ_inverseCube]
      split_ifs with hk
      · subst k
        exact totalDegree_nextInverseCube_le c _ hPos hCube _ _ _
      · exact hCube k i j

/-- At order at least three the velocity degree of the inertia coefficient
is at most the order minus two. The position convolution has at least one
factor from a degree at which the Newtonian force has already entered. -/
theorem inertiaCoefficient_compute_totalDegree_le (x v : RectanglePositionLayer (MvPolynomial σ R))
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, (x a i).totalDegree = 0)
    (hV : ∀ a i, (v a i).totalDegree ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    ((compute x v (c.map C) n).inertiaCoefficient n).totalDegree ≤ n - 2 := by
  obtain ⟨hPos, _⟩ := compute_totalDegree x v c hX hV n
  unfold inertiaCoefficient
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro k hk
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (hPos k a i) (hPos (n - k) a i)).trans
  have hk' := Finset.mem_range.mp hk
  by_cases h₂ : 2 ≤ k
  · have h : positionDegree k = k - 2 := if_neg (by omega)
    have h' := positionDegree_le (n - k)
    omega
  · have h : positionDegree (n - k) = (n - k) - 2 := if_neg (by omega)
    have h' := positionDegree_le k
    omega

end SaariVerification.RectangleCoefficientState
