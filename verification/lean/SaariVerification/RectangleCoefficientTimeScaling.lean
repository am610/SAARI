import SaariVerification.RectangleCoefficientRecurrence

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- A constant force factor multiplies the initial inverse cubes.
Their linear differential equation and the position recurrence then
carry the same factor through the Newtonian force. -/
def scalarsWithForce (c : RectangleCoefficientScalars R) (F : R) : RectangleCoefficientScalars R :=
  { c with initialInverseCube := fun i j => F * c.initialInverseCube i j }

theorem scalarsWithForce_map {S : Type*} [CommRing S] (f : R →+* S) (c : RectangleCoefficientScalars R)
    (F : R) : (scalarsWithForce c F).map f = scalarsWithForce (c.map f) (f F) := by
  cases c
  simp only [scalarsWithForce, RectangleCoefficientScalars.map, map_mul]

private def timeScale (τ : R) (J : RectangleCoefficientState R) : RectangleCoefficientState R :=
  ⟨fun n a i => τ ^ n * J.position n a i, fun n i j => τ ^ (n + 2) * J.inverseCube n i j⟩

private theorem timeScale_distanceSquare (τ : R) (J : RectangleCoefficientState R)
    (n : ℕ) (i j : Fin 4) :
    (J.timeScale τ).distanceSquare n i j = τ ^ n * J.distanceSquare n i j := by
  simp only [distanceSquare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro a _
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hPow : τ ^ k * τ ^ (n - k) = τ ^ n := by rw [← pow_add, Nat.add_sub_of_le hk']
  simp only [timeScale, ← mul_sub]
  rw [← hPow]
  ring

private theorem timeScale_nextPosition (τ : R) (J : RectangleCoefficientState R)
    (c : RectangleCoefficientScalars R) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    (J.timeScale τ).nextPosition (scalarsWithForce c (τ ^ 2)) n a i =
      τ ^ (n + 2) * J.nextPosition c n a i := by
  simp only [nextPosition, scalarsWithForce, ← mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have he : k + (n - k + 2) = n + 2 := by omega
  have hPow : τ ^ k * τ ^ (n - k + 2) = τ ^ (n + 2) := by rw [← pow_add, he]
  simp only [timeScale, ← mul_sub]
  rw [← hPow]
  ring

private theorem timeScale_nextInverseCube (τ : R) (J : RectangleCoefficientState R)
    (c : RectangleCoefficientScalars R) (n : ℕ) (i j : Fin 4) :
    (J.timeScale τ).nextInverseCube (scalarsWithForce c (τ ^ 2)) n i j =
      τ ^ (n + 1 + 2) * J.nextInverseCube c n i j := by
  by_cases hij : i = j
  · simp [nextInverseCube, hij]
  simp only [nextInverseCube, if_neg hij, scalarsWithForce]
  simp_rw [timeScale_distanceSquare]
  simp only [timeScale]
  rw [← mul_assoc, mul_neg, Finset.mul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have he : (k + 1) + (n - k + 2) = n + 1 + 2 := by omega
  have hPow : τ ^ (k + 1) * τ ^ (n - k + 2) = τ ^ (n + 1 + 2) := by rw [← pow_add, he]
  rw [← hPow]
  ring

private theorem compute_timeScale (τ : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (n : ℕ) :
    (compute x v c n).timeScale τ =
      compute x (fun a i => τ * v a i) (scalarsWithForce c (τ ^ 2)) n := by
  induction n with
  | zero =>
    ext k a i
    · simp only [timeScale, compute_zero_position]
      by_cases h₀ : k = 0
      · subst k
        simp
      · by_cases h₁ : k = 1
        · subst k
          simp
        · simp [h₀, h₁]
    · simp only [timeScale, compute_zero_inverseCube, scalarsWithForce]
      by_cases hk : k = 0
      · subst k
        simp
      · simp [hk]
  | succ n ih =>
    ext k a i
    · change τ ^ k * (compute x v c (n + 1)).position k a i = _
      rw [compute_succ_position, compute_succ_position, ← ih]
      by_cases hk : k = n + 2
      · subst k
        rw [if_pos rfl, if_pos rfl, timeScale_nextPosition]
      · simp [if_neg hk, timeScale]
    · change τ ^ (k + 2) * (compute x v c (n + 1)).inverseCube k a i = _
      rw [compute_succ_inverseCube, compute_succ_inverseCube, ← ih]
      by_cases hk : k = n + 1
      · subst k
        rw [if_pos rfl, if_pos rfl, timeScale_nextInverseCube]
      · simp [if_neg hk, timeScale]

/-- Scaling velocities by `τ` and the force by `τ²` multiplies the
inertia coefficient of degree `n` by `τⁿ`. -/
theorem inertiaCoefficient_compute_timeScale (τ : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    (compute x (fun a i => τ * v a i) (scalarsWithForce c (τ ^ 2)) n).inertiaCoefficient n =
      τ ^ n * (compute x v c n).inertiaCoefficient n := by
  rw [← compute_timeScale τ x v c n]
  simp only [inertiaCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hPow : τ ^ k * τ ^ (n - k) = τ ^ n := by rw [← pow_add, Nat.add_sub_of_le hk']
  simp only [timeScale]
  rw [← hPow]
  ring

end SaariVerification.RectangleCoefficientState
