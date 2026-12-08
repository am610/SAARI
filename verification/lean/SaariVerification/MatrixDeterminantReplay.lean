import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

/-- Compute a field determinant by eliminating the first column along
a nonzero pivot row. Keep its original row index for the cofactor sign. -/
def fieldDeterminant {K : Type*} [Field K] [DecidableEq K] :
    (n : ℕ) → Matrix (Fin n) (Fin n) K → K
  | 0, _ => 1
  | n + 1, A =>
    match (List.finRange (n + 1)).find? (fun i => decide (A i 0 ≠ 0)) with
    | none => 0
    | some k => (-1 : K) ^ (k : ℕ) * A k 0 *
        fieldDeterminant n (fun i j =>
          A (k.succAbove i) j.succ - (A (k.succAbove i) 0 / A k 0) * A k j.succ)

set_option maxHeartbeats 5000000 in
/-- The replay determinant equals the matrix determinant. -/
theorem fieldDeterminant_eq {K : Type*} [Field K] [DecidableEq K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : fieldDeterminant n A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    rw [fieldDeterminant]
    split
    next h =>
      symm
      apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro i
      by_contra hi
      exact (List.find?_eq_none.mp h i (List.mem_finRange i)) (decide_eq_true hi)
    next k hk =>
      have hk' := List.find?_some hk
      have hk₀ : A k 0 ≠ 0 := of_decide_eq_true hk'
      let c (i : Fin (n + 1)) := if i = k then 0 else -(A i 0 / A k 0)
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j => A i j + c i * A k j
      have hck : c k = 0 := by simp [c]
      have hDet : B.det = A.det :=
        Matrix.det_eq_of_forall_row_eq_smul_add_const c k hck (by intros; rfl)
      have hPivot : B k 0 = A k 0 := by simp [B, hck]
      have hCol (i : Fin (n + 1)) (hi : i ≠ k) : B i 0 = 0 := by
        change A i 0 + (if i = k then 0 else -(A i 0 / A k 0)) * A k 0 = 0
        rw [if_neg hi, neg_mul, div_mul_cancel₀ _ hk₀, add_neg_cancel]
      have hSub :
          B.submatrix k.succAbove Fin.succ = (fun i j =>
            A (k.succAbove i) j.succ - (A (k.succAbove i) 0 / A k 0) * A k j.succ) := by
        ext i j
        simp [B, c, neg_mul, sub_eq_add_neg]
      have hLaplace : B.det = (-1 : K) ^ (k : ℕ) * A k 0 * (B.submatrix k.succAbove Fin.succ).det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single_of_mem k (Finset.mem_univ k), hPivot]
        intro i _ hi
        rw [hCol i hi, mul_zero, zero_mul]
      rw [ih, ← hSub, ← hLaplace, hDet]

/-- Replay the determinant with a supplied executable inversion operation. -/
def fieldDeterminantWithInv {K : Type*} [Field K] [DecidableEq K] (inverse : K → K) :
    (n : ℕ) → Matrix (Fin n) (Fin n) K → K
  | 0, _ => 1
  | n + 1, A =>
    match (List.finRange (n + 1)).find? (fun i => decide (A i 0 ≠ 0)) with
    | none => 0
    | some k => (-1 : K) ^ (k : ℕ) * A k 0 *
        fieldDeterminantWithInv inverse n (fun i j =>
          A (k.succAbove i) j.succ - (A (k.succAbove i) 0 * inverse (A k 0)) * A k j.succ)

theorem fieldDeterminantWithInv_eq {K : Type*} [Field K] [DecidableEq K]
    (inverse : K → K) (hInv : ∀ x, inverse x = x⁻¹) (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    fieldDeterminantWithInv inverse n A = A.det := by
  rw [← fieldDeterminant_eq n A]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fieldDeterminantWithInv, fieldDeterminant]
    split
    next h => rfl
    next k hk => simp only [ih, hInv, div_eq_mul_inv]

end SaariVerification
