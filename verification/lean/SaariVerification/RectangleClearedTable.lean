import SaariVerification.RectangleClearedRecurrence
import SaariVerification.RectangleCoefficientTable

namespace SaariVerification.RectangleCoefficientState

variable {R : Type*} [CommRing R]

/-- Store the denominator-cleared coefficients degree by degree so each
row is computed once and then reused by the subsequent rows. -/
def computeClearedTable (D : R) (x v : RectanglePositionLayer R) (c : RectangleCoefficientScalars R) :
    ℕ → Table R
  | 0 => computeTable x v c 0
  | n + 1 =>
    let T := computeClearedTable D x v c n
    let J := T.toState
    T.pushCoefficients (J.clearedNextPosition D c n) (J.clearedNextInverseCube D c n)

private theorem computeClearedTable_size (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    (computeClearedTable D x v c n).positions.size = n + 2 ∧
      (computeClearedTable D x v c n).inverseCubes.size = n + 1 := by
  induction n with
  | zero => exact computeTable_size x v c 0
  | succ n ih =>
    rw [computeClearedTable]
    obtain ⟨hp, hw⟩ := (computeClearedTable D x v c n).pushCoefficients_size _ _
    constructor
    · rw [hp, ih.1]
    · rw [hw, ih.2]

theorem computeClearedTable_toState (D : R) (x v : RectanglePositionLayer R)
    (c : RectangleCoefficientScalars R) (n : ℕ) :
    (computeClearedTable D x v c n).toState = computeCleared D x v c n := by
  induction n with
  | zero => exact computeTable_toState x v c 0
  | succ n ih =>
    have hSize := computeClearedTable_size D x v c n
    rw [computeClearedTable, Table.pushCoefficients_toState, hSize.1, hSize.2, ih, computeCleared]

end SaariVerification.RectangleCoefficientState
