import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SaariVerification

open scoped BigOperators

/-- Adding combinations of a fixed set of pivot rows to the other
rows preserves the determinant. -/
theorem determinant_eq_of_add_pivot_rows {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (pivots : Finset I) (c : I → I → R)
    (hPivot : ∀ i ∈ pivots, ∀ k ∈ pivots, c i k = 0) :
    (Matrix.of fun i j => A i j + ∑ k ∈ pivots, c i k * A k j).det = A.det := by
  classical
  induction pivots using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    rfl
  | @insert k s hk ih =>
    let B : Matrix I I R := Matrix.of fun i j => A i j + ∑ l ∈ s, c i l * A l j
    have hDet : B.det = A.det := ih fun i hi l hl =>
      hPivot i (Finset.mem_insert_of_mem hi) l (Finset.mem_insert_of_mem hl)
    have hRow (j : I) : B k j = A k j := by
      change A k j + (∑ l ∈ s, c k l * A l j) = _
      rw [Finset.sum_eq_zero, add_zero]
      intro l hl
      rw [hPivot k (Finset.mem_insert_self k s) l (Finset.mem_insert_of_mem hl), zero_mul]
    rw [← hDet]
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => c i k) k
    · exact hPivot k (Finset.mem_insert_self k s) k (Finset.mem_insert_self k s)
    · intro i j
      change A i j + (∑ l ∈ insert k s, c i l * A l j) = B i j + c i k * B k j
      rw [Finset.sum_insert hk, hRow]
      simp only [B, Matrix.of_apply, add_assoc, add_left_comm, add_comm]

end SaariVerification
