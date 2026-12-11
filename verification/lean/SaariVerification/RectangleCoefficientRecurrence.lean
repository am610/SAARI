import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

/-- One Cartesian coefficient for each of the four bodies. -/
abbrev RectanglePositionLayer (R : Type*) := Fin 2 → Fin 4 → R

/-- One reciprocal coefficient for each ordered pair. -/
abbrev RectanglePairLayer (R : Type*) := Fin 4 → Fin 4 → R

@[ext] structure RectangleCoefficientState (R : Type*) where
  position : ℕ → RectanglePositionLayer R
  inverseCube : ℕ → RectanglePairLayer R

/-- Only scalar coefficients are inverted during the iteration.
Keeping them separate lets the same recurrence run over velocity polynomials. -/
structure RectangleCoefficientScalars (R : Type*) where
  half : R
  initialInverseCube : RectanglePairLayer R
  inverseCubeStep : ℕ → RectanglePairLayer R
  positionStep : ℕ → R

namespace RectangleCoefficientScalars

/-- Scalar coefficients for the unit-force Newtonian equations. -/
def ofDistances {R : Type*} [Field R] (r : RectanglePairLayer R) : RectangleCoefficientScalars R :=
  { half := (2 : R)⁻¹
    initialInverseCube := fun i j => (r i j)⁻¹ ^ 3
    inverseCubeStep := fun n i j => (((n : R) + 1) * r i j ^ 2)⁻¹
    positionStep := fun n => (((n : R) + 1) * ((n : R) + 2))⁻¹ }

def map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : RectangleCoefficientScalars R) :
    RectangleCoefficientScalars S :=
  { half := f c.half
    initialInverseCube := fun i j => f (c.initialInverseCube i j)
    inverseCubeStep := fun n i j => f (c.inverseCubeStep n i j)
    positionStep := fun n => f (c.positionStep n) }

end RectangleCoefficientScalars

namespace RectangleCoefficientState

variable {R : Type*} [CommRing R]

/-- The coefficient of a squared pair distance is the convolution of
the Cartesian pair differences in the two axes. -/
def distanceSquare (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) : R :=
  ∑ k ∈ Finset.range (n + 1), ∑ a : Fin 2,
    (J.position k a i - J.position k a j) *
      (J.position (n - k) a i - J.position (n - k) a j)

/-- Compute the next reciprocal cube from the distance-square jet.
The diagonal coefficients are zero by convention. -/
def nextInverseCube (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R) (n : ℕ) :
    RectanglePairLayer R := fun i j =>
  if i = j then 0 else
    -(∑ k ∈ Finset.range (n + 1), ((n : R) + 1 + ((k : R) + 1) * c.half) *
      J.distanceSquare (k + 1) i j * J.inverseCube (n - k) i j) *
      c.inverseCubeStep n i j

/-- Under the unit force law, divide the acceleration coefficient by
the two derivative factors to obtain the next position coefficient. -/
def nextPosition (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R) (n : ℕ) : RectanglePositionLayer R := fun a i =>
  (∑ j : Fin 4, ∑ k ∈ Finset.range (n + 1),
    (J.position k a j - J.position k a i) * J.inverseCube (n - k) i j) *
    c.positionStep n

private def initial (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    RectangleCoefficientState R :=
  { position := fun n a i => if n = 0 then x a i else if n = 1 then v a i else 0
    inverseCube := fun n i j => if n = 0 then c.initialInverseCube i j else 0 }

private def extend (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R) (n : ℕ) :
    RectangleCoefficientState R :=
  let x := J.nextPosition c n
  let w := J.nextInverseCube c n
  { position := fun k => if k = n + 2 then x else J.position k
    inverseCube := fun k => if k = n + 1 then w else J.inverseCube k }

/-- Stage n contains positions through degree n+1 and inverse cubes
through degree n. Both new coefficients use only the preceding stage. -/
def compute (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    ℕ → RectangleCoefficientState R
  | 0 => initial x v c
  | n + 1 => extend c (compute x v c n) n

theorem compute_zero_position (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (k : ℕ) (a : Fin 2) (i : Fin 4) :
    (compute x v c 0).position k a i = if k = 0 then x a i else if k = 1 then v a i else 0 :=
  rfl

theorem compute_zero_inverseCube (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (k : ℕ) (i j : Fin 4) :
    (compute x v c 0).inverseCube k i j = if k = 0 then c.initialInverseCube i j else 0 :=
  rfl

theorem compute_succ_position (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (n k : ℕ) (a : Fin 2) (i : Fin 4) :
    (compute x v c (n + 1)).position k a i =
      if k = n + 2 then (compute x v c n).nextPosition c n a i else (compute x v c n).position k a i := by
  by_cases h : k = n + 2 <;> simp [compute, extend, h]

theorem compute_succ_inverseCube (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (n k : ℕ) (i j : Fin 4) :
    (compute x v c (n + 1)).inverseCube k i j =
      if k = n + 1 then (compute x v c n).nextInverseCube c n i j else (compute x v c n).inverseCube k i j := by
  by_cases h : k = n + 1 <;> simp [compute, extend, h]

private theorem distanceSquare_congr {J L : RectangleCoefficientState R} {n : ℕ}
    (h : ∀ k ≤ n, J.position k = L.position k) (i j : Fin 4) :
    J.distanceSquare n i j = L.distanceSquare n i j := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [h k (by omega), h (n - k) (by omega)]

private theorem nextInverseCube_congr (c : RectangleCoefficientScalars R) {J L : RectangleCoefficientState R}
    (n : ℕ) (hX : ∀ k ≤ n + 1, J.position k = L.position k)
    (hW : ∀ k ≤ n, J.inverseCube k = L.inverseCube k) :
    J.nextInverseCube c n = L.nextInverseCube c n := by
  funext i j
  unfold nextInverseCube
  congr 3
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [distanceSquare_congr (fun m hm => hX m (by omega)) i j, hW (n - k) (by omega)]

private theorem nextPosition_congr (c : RectangleCoefficientScalars R) {J L : RectangleCoefficientState R}
    (n : ℕ) (hX : ∀ k ≤ n, J.position k = L.position k)
    (hW : ∀ k ≤ n, J.inverseCube k = L.inverseCube k) :
    J.nextPosition c n = L.nextPosition c n := by
  funext a i
  unfold nextPosition
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [hX k (by omega), hW (n - k) (by omega)]

/-- Any coefficients satisfying the two exact Newtonian recursions
are reproduced by the executable calculation to the required degree. -/
theorem compute_agrees (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R)
    (L : RectangleCoefficientState R)
    (hX₀ : L.position 0 = x) (hX₁ : L.position 1 = v)
    (hW₀ : L.inverseCube 0 = c.initialInverseCube)
    (hX : ∀ n, L.position (n + 2) = L.nextPosition c n)
    (hW : ∀ n, L.inverseCube (n + 1) = L.nextInverseCube c n) (n : ℕ) :
    (∀ k ≤ n + 1, (compute x v c n).position k = L.position k) ∧
      ∀ k ≤ n, (compute x v c n).inverseCube k = L.inverseCube k := by
  induction n with
  | zero =>
    constructor
    · intro k hk
      interval_cases k
      · simp [compute, initial, hX₀]
      · simp [compute, initial, hX₁]
    · intro k hk
      have hk₀ : k = 0 := by omega
      subst k
      simp [compute, initial, hW₀]
  | succ n ih =>
    constructor
    · intro k hk
      by_cases he : k = n + 2
      · subst k
        simpa only [compute, extend, if_pos rfl, hX] using
          nextPosition_congr c n (fun m hm => ih.1 m (by omega)) ih.2
      · simpa only [compute, extend, if_neg he] using ih.1 k (by omega)
    · intro k hk
      by_cases he : k = n + 1
      · subst k
        simpa only [compute, extend, if_pos rfl, hW] using nextInverseCube_congr c n ih.1 ih.2
      · simpa only [compute, extend, if_neg he] using ih.2 k (by omega)

/-- The inertia coefficients are obtained by convolution of the
position coefficients, in the same normalization as the formal series. -/
def inertiaCoefficient (J : RectangleCoefficientState R) (n : ℕ) : R :=
  ∑ i : Fin 4, ∑ a : Fin 2, ∑ k ∈ Finset.range (n + 1),
    J.position k a i * J.position (n - k) a i

theorem inertiaCoefficient_congr {J L : RectangleCoefficientState R} {n : ℕ}
    (h : ∀ k ≤ n, J.position k = L.position k) :
    J.inertiaCoefficient n = L.inertiaCoefficient n := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [h k (by omega), h (n - k) (by omega)]

section Map

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- Apply a coefficient homomorphism to every stored Taylor coefficient. -/
def map (J : RectangleCoefficientState R) : RectangleCoefficientState S :=
  { position := fun n a i => f (J.position n a i)
    inverseCube := fun n i j => f (J.inverseCube n i j) }

private theorem map_distanceSquare (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    f (J.distanceSquare n i j) = (J.map f).distanceSquare n i j := by
  simp only [distanceSquare, map, map_sum, map_mul, map_sub]

private theorem map_nextPosition (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    f (J.nextPosition c n a i) = (J.map f).nextPosition (c.map f) n a i := by
  simp only [nextPosition, map, RectangleCoefficientScalars.map, map_mul, map_sum, map_sub]

private theorem map_nextInverseCube (c : RectangleCoefficientScalars R)
    (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4) :
    f (J.nextInverseCube c n i j) = (J.map f).nextInverseCube (c.map f) n i j := by
  by_cases h : i = j <;> simp [nextInverseCube, h, map, RectangleCoefficientScalars.map, map_distanceSquare]

private theorem map_initial (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    (initial x v c).map f = initial (fun a i => f (x a i)) (fun a i => f (v a i)) (c.map f) := by
  ext n a i
  · by_cases h₀ : n = 0 <;> by_cases h₁ : n = 1 <;> simp [map, initial, h₀, h₁]
  · by_cases h₀ : n = 0 <;> simp [map, initial, h₀, RectangleCoefficientScalars.map]

private theorem map_extend (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R)
    (n : ℕ) : (extend c J n).map f = extend (c.map f) (J.map f) n := by
  ext k a i
  · by_cases h : k = n + 2 <;> simp [extend, map, h, map_nextPosition]
  · by_cases h : k = n + 1 <;> simp [extend, map, h, map_nextInverseCube]

/-- Computing the Taylor coefficients commutes with coefficient
specialization, including evaluation of symbolic velocity polynomials. -/
theorem compute_map (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    (compute x v c n).map f =
      compute (fun a i => f (x a i)) (fun a i => f (v a i)) (c.map f) n := by
  induction n with
  | zero => exact map_initial f x v c
  | succ n ih => rw [compute, compute, map_extend, ih]

theorem inertiaCoefficient_map (J : RectangleCoefficientState R) (n : ℕ) :
    f (J.inertiaCoefficient n) = (J.map f).inertiaCoefficient n := by
  simp only [inertiaCoefficient, map, map_sum, map_mul]

end Map

section Similarity

variable {K : Type*} [Field K]

private def similarity (J : RectangleCoefficientState K) (scale τ : K) : RectangleCoefficientState K :=
  { position := fun n a i => scale * τ ^ n * J.position n a i
    inverseCube := fun n i j => scale⁻¹ ^ 3 * τ ^ n * J.inverseCube n i j }

private theorem similarity_squaredLength (J : RectangleCoefficientState K) (scale τ : K)
    (n : ℕ) (i j : Fin 4) :
    (J.similarity scale τ).distanceSquare n i j = scale ^ 2 * τ ^ n * J.distanceSquare n i j := by
  rw [distanceSquare, distanceSquare, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hk' := Finset.mem_range.mp hk
  have hPow : τ ^ k * τ ^ (n - k) = τ ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  simp only [similarity]
  rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, mul_mul_mul_comm scale, hPow, ← pow_two]

private theorem similarity_nextPosition (J : RectangleCoefficientState K) (r : RectanglePairLayer K)
    (scale τ : K) (hτ : τ ^ 2 = scale⁻¹ ^ 3) (n : ℕ) (a : Fin 2) (i : Fin 4) :
    (J.similarity scale τ).nextPosition (RectangleCoefficientScalars.ofDistances (fun i j => scale * r i j))
      n a i = scale * τ ^ (n + 2) * J.nextPosition (RectangleCoefficientScalars.ofDistances r) n a i := by
  simp only [nextPosition, similarity, RectangleCoefficientScalars.ofDistances]
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hPow : τ ^ k * τ ^ (n - k) = τ ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [← mul_sub, mul_mul_mul_comm, mul_mul_mul_comm scale, hPow, pow_add τ n, hτ]
  ring

private theorem similarity_nextInverseCube (J : RectangleCoefficientState K) (r : RectanglePairLayer K)
    (scale τ : K) (hScale : scale ≠ 0) (n : ℕ) (i j : Fin 4) :
    (J.similarity scale τ).nextInverseCube (RectangleCoefficientScalars.ofDistances (fun i j => scale * r i j))
      n i j = scale⁻¹ ^ 3 * τ ^ (n + 1) * J.nextInverseCube (RectangleCoefficientScalars.ofDistances r) n i j := by
  by_cases hij : i = j
  · simp [nextInverseCube, hij]
  simp only [nextInverseCube, if_neg hij, RectangleCoefficientScalars.ofDistances]
  simp_rw [similarity_squaredLength]
  simp only [similarity]
  have hSum :
      (∑ k ∈ Finset.range (n + 1), ((n : K) + 1 + ((k : K) + 1) * (2 : K)⁻¹) *
        (scale ^ 2 * τ ^ (k + 1) * J.distanceSquare (k + 1) i j) *
        (scale⁻¹ ^ 3 * τ ^ (n - k) * J.inverseCube (n - k) i j)) =
        (scale ^ 2 * scale⁻¹ ^ 3 * τ ^ (n + 1)) *
          ∑ k ∈ Finset.range (n + 1), ((n : K) + 1 + ((k : K) + 1) * (2 : K)⁻¹) *
            J.distanceSquare (k + 1) i j * J.inverseCube (n - k) i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hPow : τ ^ (k + 1) * τ ^ (n - k) = τ ^ (n + 1) := by
      rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
    rw [← hPow]
    ring
  rw [hSum]
  let s := ∑ k ∈ Finset.range (n + 1), ((n : K) + 1 + ((k : K) + 1) * (2 : K)⁻¹) *
    J.distanceSquare (k + 1) i j * J.inverseCube (n - k) i j
  let d := (((n : K) + 1) * r i j ^ 2)⁻¹
  change -(scale ^ 2 * scale⁻¹ ^ 3 * τ ^ (n + 1) * s) * (((n : K) + 1) * (scale * r i j) ^ 2)⁻¹ =
    scale⁻¹ ^ 3 * τ ^ (n + 1) * (-s * d)
  have hDen : (((n : K) + 1) * (scale * r i j) ^ 2)⁻¹ = (scale ^ 2)⁻¹ * d := by
    dsimp only [d]
    rw [mul_pow, mul_left_comm ((n : K) + 1), mul_inv]
  have hCancel : scale ^ 2 * (scale ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hScale)
  rw [hDen]
  calc
    _ = (scale ^ 2 * (scale ^ 2)⁻¹) * (scale⁻¹ ^ 3 * τ ^ (n + 1) * (-s * d)) := by ring
    _ = _ := by rw [hCancel, one_mul]

private theorem compute_similarity (x v : RectanglePositionLayer K) (r : RectanglePairLayer K)
    (scale τ : K) (hScale : scale ≠ 0) (hτ : τ ^ 2 = scale⁻¹ ^ 3) (n : ℕ) :
    (compute x v (RectangleCoefficientScalars.ofDistances r) n).similarity scale τ =
      compute (fun a i => scale * x a i) (fun a i => scale * τ * v a i)
        (RectangleCoefficientScalars.ofDistances (fun i j => scale * r i j)) n := by
  induction n with
  | zero =>
    ext k a i
    · by_cases h₀ : k = 0
      · simp [compute, initial, similarity, h₀]
      · by_cases h₁ : k = 1 <;> simp [compute, initial, similarity, h₀, h₁]
    · by_cases h₀ : k = 0 <;>
        simp [compute, initial, similarity, h₀, RectangleCoefficientScalars.ofDistances, mul_inv, mul_pow,
          mul_comm]
  | succ n ih =>
    let J := compute x v (RectangleCoefficientScalars.ofDistances r) n
    rw [compute, compute, ← ih]
    ext k a i
    · by_cases hk : k = n + 2
      · subst k
        simp only [similarity, extend, if_pos rfl]
        exact (similarity_nextPosition J r scale τ hτ n a i).symm
      · simp [similarity, extend, hk]
    · by_cases hk : k = n + 1
      · subst k
        simp only [similarity, extend, if_pos rfl]
        exact (similarity_nextInverseCube J r scale τ hScale n a i).symm
      · simp [similarity, extend, hk]

/-- Newtonian similarity rescales the computed inertia coefficients
by the squared position scale and the corresponding time power. -/
theorem inertiaCoefficient_compute_similarity
    (x v : RectanglePositionLayer K) (r : RectanglePairLayer K)
    (scale τ : K) (hScale : scale ≠ 0) (hτ : τ ^ 2 = scale⁻¹ ^ 3) (n : ℕ) :
    (compute (fun a i => scale * x a i) (fun a i => scale * τ * v a i)
        (RectangleCoefficientScalars.ofDistances (fun i j => scale * r i j)) n).inertiaCoefficient n =
      scale ^ 2 * τ ^ n * (compute x v (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n := by
  rw [← compute_similarity x v r scale τ hScale hτ]
  simp only [inertiaCoefficient, similarity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hPow : τ ^ k * τ ^ (n - k) = τ ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [← hPow]
  ring

end Similarity

end RectangleCoefficientState

end SaariVerification
