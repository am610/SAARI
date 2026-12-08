import SaariVerification.RectangleCoefficientRecurrence

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R]

private def positionExponent (n : ℕ) : ℕ := 5 * (n - 1)
private def inverseCubeExponent (n : ℕ) : ℕ := 5 * n + 3

private def scaled (D : R) (J : RectangleCoefficientState R) : RectangleCoefficientState R :=
  ⟨fun n a i => D ^ positionExponent n * J.position n a i,
    fun n i j => D ^ inverseCubeExponent n * J.inverseCube n i j⟩

/-- Extra denominator powers for an interior product in a convolution. -/
def convolutionWeight (n k : ℕ) : ℕ := if k = 0 ∨ k = n then 0 else 5

private theorem convolutionExponent (n k : ℕ) (hk : k ≤ n) :
    convolutionWeight n k + positionExponent k + positionExponent (n - k) = positionExponent n := by
  unfold convolutionWeight positionExponent
  split_ifs with h
  · rcases h with rfl | rfl <;> omega
  · omega

/-- The denominator-cleared coefficient of the squared edge length. -/
def clearedDistanceSquare (D : R) (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) : R :=
  ∑ k ∈ Finset.range (n + 1), ∑ a : Fin 2,
    D ^ convolutionWeight n k * (J.position k a i - J.position k a j) *
      (J.position (n - k) a i - J.position (n - k) a j)

private theorem clearedDistanceSquare_scaled (D : R) (J : RectangleCoefficientState R)
    (n : ℕ) (i j : Fin 4) :
    (J.scaled D).clearedDistanceSquare D n i j = D ^ positionExponent n * J.distanceSquare n i j := by
  simp only [clearedDistanceSquare, distanceSquare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro a _
  simp only [scaled, ← mul_sub, ← convolutionExponent n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), pow_add]
  ring

/-- Scalar cofactors after clearing one denominator per scalar inverse.
The initial inverse cube, reciprocal step and position step have
respectively three, three and two scalar inverses. -/
def clearedScalars (D : R) (c : RectangleCoefficientScalars R) : RectangleCoefficientScalars R where
  half := D * c.half
  initialInverseCube i j := D ^ 3 * c.initialInverseCube i j
  inverseCubeStep n i j := D ^ 3 * c.inverseCubeStep n i j
  positionStep n := D ^ 2 * c.positionStep n

/-- The next position row in the denominator-cleared recurrence. -/
def clearedNextPosition (D : R) (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (n : ℕ) : RectanglePositionLayer R := fun a i =>
  (∑ j : Fin 4, ∑ k ∈ Finset.range (n + 1),
    (if k = 0 then 1 else D ^ 5) * (J.position k a j - J.position k a i) * J.inverseCube (n - k) i j) *
      c.positionStep n

/-- The next reciprocal-cube row in the denominator-cleared recurrence. -/
def clearedNextInverseCube (D : R) (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) : RectanglePairLayer R := fun i j =>
  if i = j then 0 else
    -D * (∑ k ∈ Finset.range (n + 1), (((n : R) + 1) * D + ((k : R) + 1) * c.half) *
      J.clearedDistanceSquare D (k + 1) i j * J.inverseCube (n - k) i j) * c.inverseCubeStep n i j

/-- The denominator-cleared Taylor recurrence. Positions of degree
`n` carry the power `5 * (n - 1)` and inverse cubes carry `5 * n + 3`. -/
def computeCleared (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    ℕ → RectangleCoefficientState R
  | 0 => compute x v c 0
  | n + 1 =>
    let J := computeCleared D x v c n
    { position := fun k => if k = n + 2 then J.clearedNextPosition D c n else J.position k
      inverseCube := fun k => if k = n + 1 then J.clearedNextInverseCube D c n else J.inverseCube k }

private theorem clearedNextPosition_scaled (D : R) (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    (J.scaled D).clearedNextPosition D (clearedScalars D c) n a i =
      D ^ positionExponent (n + 2) * J.nextPosition c n a i := by
  let S := ∑ j : Fin 4, ∑ k ∈ Finset.range (n + 1),
    (J.position k a j - J.position k a i) * J.inverseCube (n - k) i j
  have hS : (∑ j : Fin 4, ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then 1 else D ^ 5) * ((J.scaled D).position k a j - (J.scaled D).position k a i) *
        (J.scaled D).inverseCube (n - k) i j) = D ^ inverseCubeExponent n * S := by
    simp only [S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [scaled, ← mul_sub]
    by_cases h₀ : k = 0
    · subst k
      simp [positionExponent]
      ring
    · have hExp : 5 + positionExponent k + inverseCubeExponent (n - k) = inverseCubeExponent n := by
        unfold positionExponent inverseCubeExponent
        omega
      rw [if_neg h₀, ← hExp, pow_add, pow_add]
      ring
  have hExp : positionExponent (n + 2) = inverseCubeExponent n + 2 := by
    unfold positionExponent inverseCubeExponent
    omega
  rw [clearedNextPosition, hS, hExp, pow_add]
  change (D ^ inverseCubeExponent n * S) * (D ^ 2 * c.positionStep n) =
    D ^ inverseCubeExponent n * D ^ 2 * (S * c.positionStep n)
  ring

private theorem clearedNextInverseCube_scaled (D : R) (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    (J.scaled D).clearedNextInverseCube D (clearedScalars D c) n i j =
      D ^ inverseCubeExponent (n + 1) * J.nextInverseCube c n i j := by
  by_cases hij : i = j
  · simp [clearedNextInverseCube, nextInverseCube, hij]
  let S := ∑ k ∈ Finset.range (n + 1), ((n : R) + 1 + ((k : R) + 1) * c.half) *
    J.distanceSquare (k + 1) i j * J.inverseCube (n - k) i j
  have hS : (∑ k ∈ Finset.range (n + 1), (((n : R) + 1) * D + ((k : R) + 1) * (clearedScalars D c).half) *
      (J.scaled D).clearedDistanceSquare D (k + 1) i j * (J.scaled D).inverseCube (n - k) i j) =
      D ^ (1 + inverseCubeExponent n) * S := by
    simp only [S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hExp : 1 + inverseCubeExponent n = 1 + positionExponent (k + 1) + inverseCubeExponent (n - k) := by
      unfold positionExponent inverseCubeExponent
      omega
    rw [clearedDistanceSquare_scaled, hExp, pow_add, pow_add, pow_one]
    simp only [clearedScalars, scaled]
    ring
  have hExp : inverseCubeExponent (n + 1) = 1 + inverseCubeExponent n + 4 := by
    unfold inverseCubeExponent
    omega
  rw [clearedNextInverseCube, if_neg hij, hS, nextInverseCube, if_neg hij, hExp,
    pow_add D (1 + inverseCubeExponent n) 4]
  change -D * (D ^ (1 + inverseCubeExponent n) * S) * (D ^ 3 * c.inverseCubeStep n i j) =
    D ^ (1 + inverseCubeExponent n) * D ^ 4 * (-S * c.inverseCubeStep n i j)
  ring

theorem computeCleared_scaled (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (n : ℕ) : computeCleared D x v (clearedScalars D c) n = (compute x v c n).scaled D := by
  induction n with
  | zero =>
    ext k a i
    · simp only [computeCleared, scaled, compute_zero_position]
      split_ifs with h₀ h₁
      · subst k
        simp [positionExponent]
      · subst k
        simp [positionExponent]
      · simp
    · simp only [computeCleared, scaled, compute_zero_inverseCube, clearedScalars]
      by_cases hk : k = 0
      · subst k
        simp [inverseCubeExponent]
      · simp [hk]
  | succ n ih =>
    ext k a i
    · rw [computeCleared, ih]
      simp only [scaled, compute_succ_position]
      split_ifs with hk
      · subst k
        exact clearedNextPosition_scaled D c (compute x v c n) n a i
      · rfl
    · rw [computeCleared, ih]
      simp only [scaled, compute_succ_inverseCube]
      split_ifs with hk
      · subst k
        exact clearedNextInverseCube_scaled D c (compute x v c n) n a i
      · rfl

/-- The inertia coefficient after clearing the same denominator power
as in the squared-distance coefficients. -/
def clearedInertiaCoefficient (D : R) (J : RectangleCoefficientState R) (n : ℕ) : R :=
  ∑ i : Fin 4, ∑ a : Fin 2, ∑ k ∈ Finset.range (n + 1),
    D ^ convolutionWeight n k * J.position k a i * J.position (n - k) a i

theorem clearedInertiaCoefficient_computeCleared (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    (computeCleared D x v (clearedScalars D c) n).clearedInertiaCoefficient D n =
      D ^ (5 * (n - 1)) * (compute x v c n).inertiaCoefficient n := by
  change _ = D ^ positionExponent n * _
  rw [computeCleared_scaled]
  simp only [clearedInertiaCoefficient, inertiaCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaled, ← convolutionExponent n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), pow_add]
  ring

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

private theorem map_clearedDistanceSquare (D : R) (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    f (J.clearedDistanceSquare D n i j) = (J.map f).clearedDistanceSquare (f D) n i j := by
  simp only [clearedDistanceSquare, map, map_sum, map_mul, map_pow, map_sub]

private theorem map_clearedNextPosition (D : R) (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    f (J.clearedNextPosition D c n a i) = (J.map f).clearedNextPosition (f D) (c.map f) n a i := by
  simp only [clearedNextPosition, map, RectangleCoefficientScalars.map, map_sum, map_mul, map_sub,
    apply_ite f, map_one, map_pow]

private theorem map_clearedNextInverseCube (D : R) (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    f (J.clearedNextInverseCube D c n i j) = (J.map f).clearedNextInverseCube (f D) (c.map f) n i j := by
  by_cases hij : i = j <;>
    simp [clearedNextInverseCube, hij, map, RectangleCoefficientScalars.map, map_clearedDistanceSquare]

/-- The denominator-cleared recurrence can be evaluated over the
integers and then reduced, or performed directly after reduction. -/
theorem computeCleared_map (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    (computeCleared D x v c n).map f =
      computeCleared (f D) (fun a i => f (x a i)) (fun a i => f (v a i)) (c.map f) n := by
  induction n with
  | zero => exact compute_map f x v c 0
  | succ n ih =>
    rw [computeCleared, computeCleared, ← ih]
    ext k a i
    · by_cases hk : k = n + 2 <;> simp [map, hk, map_clearedNextPosition]
    · by_cases hk : k = n + 1 <;> simp [map, hk, map_clearedNextInverseCube]

theorem clearedInertiaCoefficient_map (D : R) (J : RectangleCoefficientState R) (n : ℕ) :
    f (J.clearedInertiaCoefficient D n) = (J.map f).clearedInertiaCoefficient (f D) n := by
  simp only [clearedInertiaCoefficient, map, map_sum, map_mul, map_pow]

end Map

end SaariVerification.RectangleCoefficientState
