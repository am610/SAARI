import SaariVerification.CoefficientDegreeBounds
import SaariVerification.RectangleClearedTable

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R] (B : CoefficientDegreeBounds R)

private def clearedPositionDegree (n : ℕ) : ℕ := if n = 1 then 1 else n - 2

private theorem clearedPositionDegree_le (n : ℕ) : clearedPositionDegree n ≤ n := by
  unfold clearedPositionDegree
  split_ifs <;> omega

private theorem clearedDistanceSquare_degree (D : R) (hD : B.holds 0 D) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds (clearedPositionDegree k) (J.position k a i)) (n : ℕ) (i j : Fin 4) :
    B.holds n (J.clearedDistanceSquare D n i j) := by
  unfold clearedDistanceSquare
  apply B.sum
  intro k hk
  apply B.sum
  intro a _
  have hs (m : ℕ) : B.holds m (J.position m a i - J.position m a j) :=
    B.mono (clearedPositionDegree_le m) (B.sub (hX m a i) (hX m a j))
  have h := B.mul (B.mul (B.pow_zeroDegree hD (convolutionWeight n k)) (hs k)) (hs (n - k))
  exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h

private theorem clearedNextPosition_degree (D : R) (hD : B.holds 0 D)
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds (clearedPositionDegree k) (J.position k a i))
    (hW : ∀ k i j, B.holds k (J.inverseCube k i j)) (n : ℕ) (a : Fin 2) (i : Fin 4)
    (hStep : B.holds 0 (c.positionStep n)) : B.holds n (J.clearedNextPosition D c n a i) := by
  unfold clearedNextPosition
  rw [← Nat.add_zero n]
  apply B.mul _ hStep
  apply B.sum
  intro j _
  apply B.sum
  intro k hk
  have hWeight : B.holds 0 (if k = 0 then 1 else D ^ 5) := by
    split_ifs
    · exact B.one
    · exact B.pow_zeroDegree hD 5
  have hDiff := B.mono (clearedPositionDegree_le k) (B.sub (hX k a j) (hX k a i))
  have h := B.mul (B.mul hWeight hDiff) (hW (n - k) i j)
  exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h

private theorem clearedNextInverseCube_degree (D : R) (hD : B.holds 0 D)
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds (clearedPositionDegree k) (J.position k a i))
    (hW : ∀ k i j, B.holds k (J.inverseCube k i j)) (n : ℕ) (i j : Fin 4)
    (hHalf : B.holds 0 c.half) (hStep : B.holds 0 (c.inverseCubeStep n i j)) :
    B.holds (n + 1) (J.clearedNextInverseCube D c n i j) := by
  unfold clearedNextInverseCube
  split_ifs
  · exact B.zero_le _
  · have hsum : B.holds (n + 1) (∑ k ∈ Finset.range (n + 1),
        (((n : R) + 1) * D + ((k : R) + 1) * c.half) * J.clearedDistanceSquare D (k + 1) i j *
          J.inverseCube (n - k) i j) := by
      apply B.sum
      intro k hk
      have hn := B.add (B.natCast_zeroDegree n) B.one
      have hk₀ := B.add (B.natCast_zeroDegree k) B.one
      have hConst : B.holds 0 (((n : R) + 1) * D + ((k : R) + 1) * c.half) :=
        B.add (B.mul hn hD) (B.mul hk₀ hHalf)
      have h := B.mul (B.mul hConst (clearedDistanceSquare_degree B D hD J hX (k + 1) i j))
        (hW (n - k) i j)
      exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h
    simpa only [Nat.zero_add, Nat.add_zero] using B.mul (B.mul (B.neg hD) hsum) hStep

private theorem computeCleared_degree (D : R) (hD : B.holds 0 D) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, B.holds 0 (x a i)) (hV : ∀ a i, B.holds 1 (v a i))
    (hInit : ∀ i j, B.holds 0 (c.initialInverseCube i j)) (hHalf : B.holds 0 c.half)
    (hStep : ∀ n, B.holds 0 (c.positionStep n))
    (hCube : ∀ n i j, B.holds 0 (c.inverseCubeStep n i j)) (n : ℕ) :
    let J := computeCleared D x v c n
    (∀ k a i, B.holds (clearedPositionDegree k) (J.position k a i)) ∧
      (∀ k i j, B.holds k (J.inverseCube k i j)) := by
  induction n with
  | zero =>
    simp only [computeCleared]
    constructor
    · intro k a i
      rw [compute_zero_position]
      split_ifs with hk h₁
      · subst k
        exact hX a i
      · subst k
        exact hV a i
      · exact B.zero_le _
    · intro k i j
      rw [compute_zero_inverseCube]
      split_ifs with hk
      · subst k
        exact hInit i j
      · exact B.zero_le _
  | succ n ih =>
    obtain ⟨hXn, hWn⟩ := ih
    constructor
    · intro k a i
      change B.holds (clearedPositionDegree k)
        ((if k = n + 2 then (computeCleared D x v c n).clearedNextPosition D c n
          else (computeCleared D x v c n).position k) a i)
      split_ifs with hk
      · subst k
        have he : clearedPositionDegree (n + 2) = n := by unfold clearedPositionDegree; split_ifs <;> omega
        rw [he]
        exact clearedNextPosition_degree B D hD c _ hXn hWn n a i (hStep n)
      · exact hXn k a i
    · intro k i j
      change B.holds k
        ((if k = n + 1 then (computeCleared D x v c n).clearedNextInverseCube D c n
          else (computeCleared D x v c n).inverseCube k) i j)
      split_ifs with hk
      · subst k
        exact clearedNextInverseCube_degree B D hD c _ hXn hWn n i j hHalf (hCube n i j)
      · exact hWn k i j

/-- Clearing the scalar denominators preserves the degree bound
of order minus two for the higher inertia coefficients. -/
theorem clearedInertiaCoefficient_degree (D : R) (hD : B.holds 0 D) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, B.holds 0 (x a i)) (hV : ∀ a i, B.holds 1 (v a i))
    (hInit : ∀ i j, B.holds 0 (c.initialInverseCube i j)) (hHalf : B.holds 0 c.half)
    (hStep : ∀ n, B.holds 0 (c.positionStep n))
    (hCube : ∀ n i j, B.holds 0 (c.inverseCubeStep n i j)) (n : ℕ) (hn : 3 ≤ n) :
    B.holds (n - 2) ((computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n) := by
  rw [computeClearedTable_toState]
  obtain ⟨hPos, _⟩ := computeCleared_degree B D hD x v c hX hV hInit hHalf hStep hCube n
  unfold clearedInertiaCoefficient
  apply B.sum
  intro i _
  apply B.sum
  intro a _
  apply B.sum
  intro k hk
  apply B.mono _ (B.mul (B.mul (B.pow_zeroDegree hD (convolutionWeight n k)) (hPos k a i)) (hPos (n - k) a i))
  have hk' := Finset.mem_range.mp hk
  by_cases h₂ : 2 ≤ k
  · have he : clearedPositionDegree k = k - 2 := if_neg (by omega)
    have h := clearedPositionDegree_le (n - k)
    omega
  · have he : clearedPositionDegree (n - k) = (n - k) - 2 := if_neg (by omega)
    have h := clearedPositionDegree_le k
    omega

private theorem clearedDistanceSquare_timeDegree (D : R) (hD : B.holds 0 D) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds k (J.position k a i)) (n : ℕ) (i j : Fin 4) :
    B.holds n (J.clearedDistanceSquare D n i j) := by
  unfold clearedDistanceSquare
  apply B.sum
  intro k hk
  apply B.sum
  intro a _
  have hs (m : ℕ) : B.holds m (J.position m a i - J.position m a j) :=
    B.sub (hX m a i) (hX m a j)
  have h := B.mul (B.mul (B.pow_zeroDegree hD (convolutionWeight n k)) (hs k)) (hs (n - k))
  exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h

private theorem clearedNextPosition_timeDegree (D : R) (hD : B.holds 0 D)
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds k (J.position k a i))
    (hW : ∀ k i j, B.holds (k + 2) (J.inverseCube k i j)) (n : ℕ) (a : Fin 2) (i : Fin 4)
    (hStep : B.holds 0 (c.positionStep n)) : B.holds (n + 2) (J.clearedNextPosition D c n a i) := by
  unfold clearedNextPosition
  rw [← Nat.add_zero (n + 2)]
  apply B.mul _ hStep
  apply B.sum
  intro j _
  apply B.sum
  intro k hk
  have hWeight : B.holds 0 (if k = 0 then 1 else D ^ 5) := by
    split_ifs
    · exact B.one
    · exact B.pow_zeroDegree hD 5
  have hDiff := B.sub (hX k a j) (hX k a i)
  have h := B.mul (B.mul hWeight hDiff) (hW (n - k) i j)
  exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h

private theorem clearedNextInverseCube_timeDegree (D : R) (hD : B.holds 0 D)
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (hX : ∀ k a i, B.holds k (J.position k a i))
    (hW : ∀ k i j, B.holds (k + 2) (J.inverseCube k i j)) (n : ℕ) (i j : Fin 4)
    (hHalf : B.holds 0 c.half) (hStep : B.holds 0 (c.inverseCubeStep n i j)) :
    B.holds (n + 1 + 2) (J.clearedNextInverseCube D c n i j) := by
  unfold clearedNextInverseCube
  split_ifs
  · exact B.zero_le _
  · have hsum : B.holds (n + 1 + 2) (∑ k ∈ Finset.range (n + 1),
        (((n : R) + 1) * D + ((k : R) + 1) * c.half) * J.clearedDistanceSquare D (k + 1) i j *
          J.inverseCube (n - k) i j) := by
      apply B.sum
      intro k hk
      have hn := B.add (B.natCast_zeroDegree n) B.one
      have hk₀ := B.add (B.natCast_zeroDegree k) B.one
      have hConst : B.holds 0 (((n : R) + 1) * D + ((k : R) + 1) * c.half) :=
        B.add (B.mul hn hD) (B.mul hk₀ hHalf)
      have h := B.mul (B.mul hConst (clearedDistanceSquare_timeDegree B D hD J hX (k + 1) i j))
        (hW (n - k) i j)
      exact B.mono (by have hk' := Finset.mem_range.mp hk; omega) h
    simpa only [Nat.zero_add, Nat.add_zero] using B.mul (B.mul (B.neg hD) hsum) hStep

private theorem computeCleared_timeDegree (D : R) (hD : B.holds 0 D) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, B.holds 0 (x a i)) (hV : ∀ a i, B.holds 1 (v a i))
    (hInit : ∀ i j, B.holds 2 (c.initialInverseCube i j)) (hHalf : B.holds 0 c.half)
    (hStep : ∀ n, B.holds 0 (c.positionStep n))
    (hCube : ∀ n i j, B.holds 0 (c.inverseCubeStep n i j)) (n : ℕ) :
    let J := computeCleared D x v c n
    (∀ k a i, B.holds k (J.position k a i)) ∧
      (∀ k i j, B.holds (k + 2) (J.inverseCube k i j)) := by
  induction n with
  | zero =>
    simp only [computeCleared]
    constructor
    · intro k a i
      rw [compute_zero_position]
      split_ifs with hk h₁
      · subst k
        exact hX a i
      · subst k
        exact hV a i
      · exact B.zero_le _
    · intro k i j
      rw [compute_zero_inverseCube]
      split_ifs with hk
      · subst k
        exact hInit i j
      · exact B.zero_le _
  | succ n ih =>
    obtain ⟨hXn, hWn⟩ := ih
    constructor
    · intro k a i
      change B.holds k
        ((if k = n + 2 then (computeCleared D x v c n).clearedNextPosition D c n
          else (computeCleared D x v c n).position k) a i)
      split_ifs with hk
      · subst k
        exact clearedNextPosition_timeDegree B D hD c _ hXn hWn n a i (hStep n)
      · exact hXn k a i
    · intro k i j
      change B.holds (k + 2)
        ((if k = n + 1 then (computeCleared D x v c n).clearedNextInverseCube D c n
          else (computeCleared D x v c n).inverseCube k) i j)
      split_ifs with hk
      · subst k
        exact clearedNextInverseCube_timeDegree B D hD c _ hXn hWn n i j hHalf (hCube n i j)
      · exact hWn k i j

/-- When the velocities have degree one and the scaled force has
degree two, every cleared inertia coefficient has degree at most
its Taylor order. -/
theorem clearedInertiaCoefficient_timeDegree (D : R) (hD : B.holds 0 D) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (hX : ∀ a i, B.holds 0 (x a i)) (hV : ∀ a i, B.holds 1 (v a i))
    (hInit : ∀ i j, B.holds 2 (c.initialInverseCube i j)) (hHalf : B.holds 0 c.half)
    (hStep : ∀ n, B.holds 0 (c.positionStep n))
    (hCube : ∀ n i j, B.holds 0 (c.inverseCubeStep n i j)) (n : ℕ) :
    B.holds n ((computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n) := by
  rw [computeClearedTable_toState]
  obtain ⟨hPos, _⟩ := computeCleared_timeDegree B D hD x v c hX hV hInit hHalf hStep hCube n
  unfold clearedInertiaCoefficient
  apply B.sum
  intro i _
  apply B.sum
  intro a _
  apply B.sum
  intro k hk
  apply B.mono _ (B.mul (B.mul (B.pow_zeroDegree hD (convolutionWeight n k)) (hPos k a i)) (hPos (n - k) a i))
  have hk' := Finset.mem_range.mp hk
  omega

end SaariVerification.RectangleCoefficientState
