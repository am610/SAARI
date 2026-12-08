import SaariVerification.CoefficientMagnitude
import SaariVerification.RectangleClearedRecurrence

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

/-- Uniform magnitude bounds for the scalar inputs of the cleared recurrence. -/
structure ScalarMagnitudeBounds where
  denominator : ℕ
  half : ℕ
  initialCube : ℕ
  cubeStep : ℕ
  positionStep : ℕ

/-- One magnitude bound for every entry of each coefficient row. -/
structure DegreeMagnitudeBounds where
  position : ℕ → ℕ
  inverseCube : ℕ → ℕ

private def magnitudeDistance (D : ℕ) (B : DegreeMagnitudeBounds) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ∑ _ : Fin 2,
    D ^ convolutionWeight n k * (B.position k + B.position k) * (B.position (n - k) + B.position (n - k))

private def magnitudeNextPosition (s : ScalarMagnitudeBounds) (B : DegreeMagnitudeBounds) (n : ℕ) : ℕ :=
  (∑ _ : Fin 4, ∑ k ∈ Finset.range (n + 1),
    (if k = 0 then 1 else s.denominator ^ 5) * (B.position k + B.position k) * B.inverseCube (n - k)) *
      s.positionStep

private def magnitudeNextInverseCube (s : ScalarMagnitudeBounds) (B : DegreeMagnitudeBounds) (n : ℕ) : ℕ :=
  s.denominator * (∑ k ∈ Finset.range (n + 1), ((n + 1) * s.denominator + (k + 1) * s.half) *
    magnitudeDistance s.denominator B (k + 1) * B.inverseCube (n - k)) * s.cubeStep

/-- Propagate magnitude bounds using addition in place of subtraction. -/
def computeMagnitudeBounds (s : ScalarMagnitudeBounds) (x v : ℕ) : ℕ → DegreeMagnitudeBounds
  | 0 => ⟨fun k => if k = 0 then x else if k = 1 then v else 0, fun k => if k = 0 then s.initialCube else 0⟩
  | n + 1 =>
    let B := computeMagnitudeBounds s x v n
    ⟨fun k => if k = n + 2 then magnitudeNextPosition s B n else B.position k,
      fun k => if k = n + 1 then magnitudeNextInverseCube s B n else B.inverseCube k⟩

/-- The magnitude bound of the denominator-cleared inertia coefficient. -/
def inertiaMagnitudeBound (D : ℕ) (B : DegreeMagnitudeBounds) (n : ℕ) : ℕ :=
  ∑ _ : Fin 4, ∑ _ : Fin 2, ∑ k ∈ Finset.range (n + 1),
    D ^ convolutionWeight n k * B.position k * B.position (n - k)

section

variable {R : Type*} [CommRing R] (M : CoefficientMagnitude R)

private def holdsFor (B : DegreeMagnitudeBounds) (J : RectangleCoefficientState R) : Prop :=
  (∀ k a i, M.size (J.position k a i) ≤ B.position k) ∧
  (∀ k i j, M.size (J.inverseCube k i j) ≤ B.inverseCube k)

private theorem magnitudeDistance_le (D : R) (d : ℕ) (hD : M.size D ≤ d)
    (B : DegreeMagnitudeBounds) (J : RectangleCoefficientState R) (hB : holdsFor M B J)
    (n : ℕ) (i j : Fin 4) : M.size (J.clearedDistanceSquare D n i j) ≤ magnitudeDistance d B n := by
  unfold clearedDistanceSquare magnitudeDistance
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  apply (M.mul _ _).trans
  apply Nat.mul_le_mul
  · apply (M.mul _ _).trans
    exact Nat.mul_le_mul ((M.pow_le _ _).trans (Nat.pow_le_pow_left hD _))
      ((M.sub_le _ _).trans (Nat.add_le_add (hB.1 _ _ _) (hB.1 _ _ _)))
  · exact (M.sub_le _ _).trans (Nat.add_le_add (hB.1 _ _ _) (hB.1 _ _ _))

private theorem magnitudeNextPosition_le (D : R) (s : ScalarMagnitudeBounds) (hD : M.size D ≤ s.denominator)
    (c : RectangleCoefficientScalars R) (B : DegreeMagnitudeBounds) (J : RectangleCoefficientState R)
    (hB : holdsFor M B J) (n : ℕ) (hStep : M.size (c.positionStep n) ≤ s.positionStep) (a : Fin 2) (i : Fin 4) :
    M.size (J.clearedNextPosition D c n a i) ≤ magnitudeNextPosition s B n := by
  unfold clearedNextPosition magnitudeNextPosition
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ hStep
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ (hB.2 _ _ _)
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ ((M.sub_le _ _).trans (Nat.add_le_add (hB.1 _ _ _) (hB.1 _ _ _)))
  split_ifs
  · exact M.one
  · exact (M.pow_le _ _).trans (Nat.pow_le_pow_left hD _)

private theorem magnitudeNextInverseCube_le (D : R) (s : ScalarMagnitudeBounds) (hD : M.size D ≤ s.denominator)
    (c : RectangleCoefficientScalars R) (B : DegreeMagnitudeBounds) (J : RectangleCoefficientState R)
    (hB : holdsFor M B J) (n : ℕ) (hHalf : M.size c.half ≤ s.half) (i j : Fin 4)
    (hStep : M.size (c.inverseCubeStep n i j) ≤ s.cubeStep) :
    M.size (J.clearedNextInverseCube D c n i j) ≤ magnitudeNextInverseCube s B n := by
  by_cases hij : i = j
  · simp [clearedNextInverseCube, hij, M.zero]
  simp only [clearedNextInverseCube, if_neg hij, magnitudeNextInverseCube]
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ hStep
  apply (M.mul _ _).trans
  rw [M.neg]
  refine Nat.mul_le_mul hD ?_
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ (hB.2 _ _ _)
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ (magnitudeDistance_le M D _ hD B J hB (k + 1) i j)
  apply (M.add _ _).trans
  refine Nat.add_le_add ((M.mul _ _).trans (Nat.mul_le_mul ?_ hD))
    ((M.mul _ _).trans (Nat.mul_le_mul ?_ hHalf))
  · simpa only [Nat.cast_succ] using M.natCast_le (n + 1)
  · simpa only [Nat.cast_succ] using M.natCast_le (k + 1)

private theorem computeMagnitudeBounds_holds (s : ScalarMagnitudeBounds) (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (bx bv : ℕ) (hD : M.size D ≤ s.denominator)
    (hx : ∀ a i, M.size (x a i) ≤ bx) (hv : ∀ a i, M.size (v a i) ≤ bv)
    (hInitial : ∀ i j, M.size (c.initialInverseCube i j) ≤ s.initialCube)
    (hHalf : M.size c.half ≤ s.half) (hW : ∀ n i j, M.size (c.inverseCubeStep n i j) ≤ s.cubeStep)
    (hX : ∀ n, M.size (c.positionStep n) ≤ s.positionStep) (n : ℕ) :
    holdsFor M (computeMagnitudeBounds s bx bv n) (computeCleared D x v c n) := by
  induction n with
  | zero =>
    constructor
    · intro k a i
      simp only [computeMagnitudeBounds, computeCleared, compute_zero_position]
      by_cases h₀ : k = 0
      · simpa only [if_pos h₀] using hx a i
      · by_cases h₁ : k = 1
        · simpa only [if_neg h₀, if_pos h₁] using hv a i
        · simp [h₀, h₁, M.zero]
    · intro k i j
      simp only [computeMagnitudeBounds, computeCleared, compute_zero_inverseCube]
      by_cases h₀ : k = 0
      · simpa only [if_pos h₀] using hInitial i j
      · simp [h₀, M.zero]
  | succ n ih =>
    constructor
    · intro k a i
      by_cases hk : k = n + 2
      · simpa only [computeMagnitudeBounds, computeCleared, if_pos hk] using
          magnitudeNextPosition_le M D s hD c _ _ ih n (hX n) a i
      · simpa only [computeMagnitudeBounds, computeCleared, if_neg hk] using ih.1 k a i
    · intro k i j
      by_cases hk : k = n + 1
      · simpa only [computeMagnitudeBounds, computeCleared, if_pos hk] using
          magnitudeNextInverseCube_le M D s hD c _ _ ih n hHalf i j (hW n i j)
      · simpa only [computeMagnitudeBounds, computeCleared, if_neg hk] using ih.2 k i j

/-- The arithmetic recurrence bounds the absolute coefficient size of
the computed inertia polynomial. -/
theorem clearedInertiaCoefficient_magnitude_le (s : ScalarMagnitudeBounds) (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (bx bv : ℕ) (hD : M.size D ≤ s.denominator)
    (hx : ∀ a i, M.size (x a i) ≤ bx) (hv : ∀ a i, M.size (v a i) ≤ bv)
    (hInitial : ∀ i j, M.size (c.initialInverseCube i j) ≤ s.initialCube)
    (hHalf : M.size c.half ≤ s.half) (hW : ∀ n i j, M.size (c.inverseCubeStep n i j) ≤ s.cubeStep)
    (hX : ∀ n, M.size (c.positionStep n) ≤ s.positionStep) (n : ℕ) :
    M.size ((computeCleared D x v c n).clearedInertiaCoefficient D n) ≤
      inertiaMagnitudeBound s.denominator (computeMagnitudeBounds s bx bv n) n := by
  have h := computeMagnitudeBounds_holds M s D x v c bx bv hD hx hv hInitial hHalf hW hX n
  unfold clearedInertiaCoefficient inertiaMagnitudeBound
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  apply (M.sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  apply (M.mul _ _).trans
  refine Nat.mul_le_mul ?_ (h.1 _ _ _)
  exact (M.mul _ _).trans (Nat.mul_le_mul ((M.pow_le _ _).trans (Nat.pow_le_pow_left hD _)) (h.1 _ _ _))

end

end SaariVerification.RectangleCoefficientState
