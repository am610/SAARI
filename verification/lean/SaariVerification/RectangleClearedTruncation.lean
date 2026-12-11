import SaariVerification.RectangleClearedTable

namespace SaariVerification.RectangleCoefficientState

open scoped BigOperators

variable {R : Type*} [CommRing R]

private theorem computeCleared_position_stable (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) {m n k : ℕ} (hmn : m ≤ n) (hk : k ≤ m + 1) (a : Fin 2) (i : Fin 4) :
    (computeCleared D x v c n).position k a i = (computeCleared D x v c m).position k a i := by
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
    have hk' : k ≤ n + 1 := hk.trans (Nat.succ_le_succ hmn)
    change (if k = n + 2 then (computeCleared D x v c n).clearedNextPosition D c n else
      (computeCleared D x v c n).position k) a i = _
    rw [if_neg (show k ≠ n + 2 by omega)]
    exact ih

private theorem clearedInertiaCoefficient_eq_of_positions (D : R) (J K : RectangleCoefficientState R)
    (n : ℕ) (h : ∀ k ≤ n, ∀ a i, J.position k a i = K.position k a i) :
    J.clearedInertiaCoefficient D n = K.clearedInertiaCoefficient D n := by
  unfold clearedInertiaCoefficient
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [h k (by omega), h (n - k) (by omega)]

/-- Stop the cleared recurrence after its final needed position row.
The reciprocal cube of that degree does not enter the inertia coefficient. -/
def computeClearedInertia (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) : ℕ → R
  | 0 => (computeClearedTable D x v c 0).toState.clearedInertiaCoefficient D 0
  | 1 => (computeClearedTable D x v c 0).toState.clearedInertiaCoefficient D 1
  | n + 2 =>
    let T := computeClearedTable D x v c n
    (T.pushCoefficients (T.toState.clearedNextPosition D c n) (fun _ _ => 0)).toState.clearedInertiaCoefficient D (n + 2)

theorem computeClearedInertia_eq (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) (n : ℕ) :
    computeClearedInertia D x v c n = (computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n := by
  obtain _ | _ | n := n
  · rfl
  · rw [computeClearedInertia, computeClearedTable_toState, computeClearedTable_toState]
    apply clearedInertiaCoefficient_eq_of_positions
    intro k hk a i
    exact (computeCleared_position_stable D x v c (by decide : 0 ≤ 1) hk a i).symm
  · let T := computeClearedTable D x v c n
    have hPos (k : ℕ) (a : Fin 2) (i : Fin 4) :
        (T.pushCoefficients (T.toState.clearedNextPosition D c n) (fun _ _ => 0)).toState.position k a i =
          (computeClearedTable D x v c (n + 1)).toState.position k a i := rfl
    calc
      _ = (computeClearedTable D x v c (n + 1)).toState.clearedInertiaCoefficient D (n + 2) := by
        apply clearedInertiaCoefficient_eq_of_positions
        intro k _ a i
        exact hPos k a i
      _ = _ := by
        rw [computeClearedTable_toState, computeClearedTable_toState]
        apply clearedInertiaCoefficient_eq_of_positions
        intro k hk a i
        exact (computeCleared_position_stable D x v c (by omega : n + 1 ≤ n + 2) (by omega) a i).symm

end SaariVerification.RectangleCoefficientState
