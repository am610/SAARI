import SaariVerification.RectangleCoefficientRecurrence

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Permute body and axis labels, and apply a sign to each Cartesian axis. -/
def transformPosition (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (x : RectanglePositionLayer R) : RectanglePositionLayer R := fun a i => s a * x (e a) (p i)

/-- Transform the pair-indexed scalar inputs with the body labels. -/
def transformScalars (p : Equiv.Perm (Fin 4)) (c : RectangleCoefficientScalars R) : RectangleCoefficientScalars R :=
  { c with initialInverseCube := fun i j => c.initialInverseCube (p i) (p j)
           inverseCubeStep := fun n i j => c.inverseCubeStep n (p i) (p j) }

def transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (J : RectangleCoefficientState R) : RectangleCoefficientState R :=
  ⟨fun n => transformPosition e p s (J.position n), fun n i j => J.inverseCube n (p i) (p j)⟩

private theorem signed_product (s : R) (hs : s ^ 2 = 1) (x y : R) : (s * x) * (s * y) = x * y := by
  calc
    _ = s ^ 2 * (x * y) := by ring
    _ = _ := by rw [hs, one_mul]

private theorem distanceSquare_transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (hs : ∀ a, s a ^ 2 = 1) (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    (J.transform e p s).distanceSquare n i j = J.distanceSquare n (p i) (p j) := by
  unfold distanceSquare
  apply Finset.sum_congr rfl
  intro k _
  simp only [transform, transformPosition, ← mul_sub, signed_product _ (hs _)]
  exact Equiv.sum_comp e (fun a => (J.position k a (p i) - J.position k a (p j)) *
    (J.position (n - k) a (p i) - J.position (n - k) a (p j)))

private theorem nextPosition_transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (J : RectangleCoefficientState R) (c : RectangleCoefficientScalars R) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    (J.transform e p s).nextPosition (transformScalars p c) n a i = s a * J.nextPosition c n (e a) (p i) := by
  simp only [nextPosition, transform, transformPosition, transformScalars, ← mul_sub, mul_assoc, ← Finset.mul_sum]
  rw [Equiv.sum_comp p (fun j => ∑ k ∈ Finset.range (n + 1),
    (J.position k (e a) j - J.position k (e a) (p i)) * J.inverseCube (n - k) (p i) j)]

private theorem nextInverseCube_transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (hs : ∀ a, s a ^ 2 = 1) (J : RectangleCoefficientState R) (c : RectangleCoefficientScalars R)
    (n : ℕ) (i j : Fin 4) :
    (J.transform e p s).nextInverseCube (transformScalars p c) n i j = J.nextInverseCube c n (p i) (p j) := by
  simp only [nextInverseCube, transformScalars, distanceSquare_transform e p s hs, p.injective.eq_iff]
  rfl

/-- The exact coefficient recurrence commutes with body relabeling
and signed permutations of Cartesian axes. -/
theorem compute_transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (hs : ∀ a, s a ^ 2 = 1) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    compute (transformPosition e p s x) (transformPosition e p s v) (transformScalars p c) n =
      (compute x v c n).transform e p s := by
  induction n with
  | zero =>
    ext k a i
    · simp only [transform, transformPosition, compute_zero_position, mul_ite, mul_zero]
    · simp only [transform, transformScalars, compute_zero_inverseCube]
  | succ n ih =>
    ext k a i
    · change (compute _ _ _ (n + 1)).position k a i = s a * (compute x v c (n + 1)).position k (e a) (p i)
      rw [compute_succ_position, compute_succ_position, ih, nextPosition_transform]
      split_ifs <;> rfl
    · change (compute _ _ _ (n + 1)).inverseCube k a i = (compute x v c (n + 1)).inverseCube k (p a) (p i)
      rw [compute_succ_inverseCube, compute_succ_inverseCube, ih, nextInverseCube_transform e p s hs]
      rfl

theorem inertiaCoefficient_transform (e : Equiv.Perm (Fin 2)) (p : Equiv.Perm (Fin 4)) (s : Fin 2 → R)
    (hs : ∀ a, s a ^ 2 = 1) (J : RectangleCoefficientState R) (n : ℕ) :
    (J.transform e p s).inertiaCoefficient n = J.inertiaCoefficient n := by
  simp only [inertiaCoefficient, transform, transformPosition, signed_product _ (hs _)]
  have hAxis (i : Fin 4) := Equiv.sum_comp e (fun a => ∑ k ∈ Finset.range (n + 1),
    J.position k a i * J.position (n - k) a i)
  simp only [hAxis]
  exact Equiv.sum_comp p (fun i => ∑ a : Fin 2, ∑ k ∈ Finset.range (n + 1),
    J.position k a i * J.position (n - k) a i)

end SaariVerification.RectangleCoefficientState
