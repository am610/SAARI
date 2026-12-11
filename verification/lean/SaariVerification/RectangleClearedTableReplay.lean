import SaariVerification.RectangleClearedTruncation

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

def zeroInverseCubeRow (R : Type*) [CommRing R] : Vector (Vector R 4) 4 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => 0

def clearedInertiaFromFinalRow {R : Type*} [CommRing R] (D : R) (T : Table R) (p : Vector (Vector R 4) 2)
    (n : ℕ) : R :=
  clearedInertiaCoefficient D (Table.mk (T.positions.push p) (T.inverseCubes.push (zeroInverseCubeRow R))).toState n

/-- A checked preceding table and final position row are sufficient for
evaluating the inertia coefficient. -/
theorem computeClearedInertia_of_lastRow {R : Type*} [CommRing R] (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (n : ℕ) (T : Table R) (p : Vector (Vector R 4) 2)
    (hT : computeClearedTable D x v c n = T)
    (hP : Vector.ofFn (fun a => Vector.ofFn ((T.toState.clearedNextPosition D c n) a)) = p) :
    computeClearedInertia D x v c (n + 2) = clearedInertiaFromFinalRow D T p (n + 2) := by
  rw [computeClearedInertia, hT, clearedInertiaFromFinalRow]
  change clearedInertiaCoefficient D
    (Table.mk (T.positions.push (Vector.ofFn (fun a => Vector.ofFn ((T.toState.clearedNextPosition D c n) a))))
      (T.inverseCubes.push (zeroInverseCubeRow R))).toState (n + 2) = _
  rw [hP]

/-- One body and axis contribution to an inertia coefficient. -/
def clearedInertiaCell {R : Type*} [CommRing R] (D : R) (J : RectangleCoefficientState R)
    (n : ℕ) (i : Fin 4) (a : Fin 2) : R :=
  ∑ j ∈ Finset.range (n + 1), D ^ convolutionWeight n j * J.position j a i * J.position (n - j) a i

theorem clearedInertiaFromFinalRow_of_cells {R : Type*} [CommRing R] (D : R) (T : Table R)
    (p : Vector (Vector R 4) 2) (n : ℕ) (J : RectangleCoefficientState R) (cells : Fin 4 → Fin 2 → R)
    (hj : (Table.mk (T.positions.push p) (T.inverseCubes.push (zeroInverseCubeRow R))).toState = J)
    (h : ∀ i a, clearedInertiaCell D J n i a = cells i a) :
    clearedInertiaFromFinalRow D T p n = ∑ i : Fin 4, ∑ a : Fin 2, cells i a := by
  rw [clearedInertiaFromFinalRow, hj, clearedInertiaCoefficient]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => h i a))

theorem pow_convolutionWeight_eq {R : Type*} [Monoid R] (D : R) (n k : ℕ) :
    D ^ convolutionWeight n k = if k = 0 ∨ k = n then 1 else D ^ 5 := by
  unfold convolutionWeight
  split_ifs <;> simp only [pow_zero]

/-- Appending a coefficient row preserves the squared distances at old degrees. -/
theorem clearedDistanceSquare_of_pushed_rows {R : Type*} [CommRing R] (D : R) (T : Table R)
    (p : Vector (Vector R 4) 2) (w : Vector (Vector R 4) 4) (n : ℕ) (hn : n < T.positions.size) (i j : Fin 4) :
    (Table.mk (T.positions.push p) (T.inverseCubes.push w)).toState.clearedDistanceSquare D n i j =
      T.toState.clearedDistanceSquare D n i j := by
  have hp (k : ℕ) (hk : k ≤ n) (a : Fin 2) (b : Fin 4) :
      (Table.mk (T.positions.push p) (T.inverseCubes.push w)).toState.position k a b =
        T.toState.position k a b := by
    simp only [Table.toState, Array.getElem?_push, if_neg (ne_of_lt (hk.trans_lt hn))]
  unfold clearedDistanceSquare
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply Finset.sum_congr rfl
  intro a _
  rw [hp k hk' a i, hp k hk' a j, hp (n - k) (Nat.sub_le _ _) a i, hp (n - k) (Nat.sub_le _ _) a j]

/-- The recurrence can reuse separately checked squared-distance coefficients. -/
theorem clearedNextInverseCube_of_distanceCoefficients {R : Type*} [CommRing R] (D : R)
    (c : RectangleCoefficientScalars R) (J : RectangleCoefficientState R) (n : ℕ) (i j : Fin 4)
    (d : ℕ → R) (h : ∀ k ≤ n, J.clearedDistanceSquare D (k + 1) i j = d k) :
    J.clearedNextInverseCube D c n i j = if i = j then 0 else
      -D * (∑ k ∈ Finset.range (n + 1), (((n : R) + 1) * D + ((k : R) + 1) * c.half) *
        d k * J.inverseCube (n - k) i j) * c.inverseCubeStep n i j := by
  unfold clearedNextInverseCube
  congr 3
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end SaariVerification.RectangleCoefficientState
