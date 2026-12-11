import Mathlib.LinearAlgebra.Matrix.Block

namespace SaariVerification

open scoped BigOperators

def unitLowerMatrix {R : Type*} [Zero R] [One R] {n : ℕ}
    (entries : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j < i then entries i j else if i = j then 1 else 0

def upperMatrix {R : Type*} [Zero R] {n : ℕ}
    (entries : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i ≤ j then entries i j else 0

/-- An exact entrywise unit-lower times upper factorization checks the
determinant using only the diagonal entries. -/
theorem det_eq_diagonal_product_of_lu {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (lower upper : Fin n → Fin n → R)
    (hLU : A = unitLowerMatrix lower * upperMatrix upper) :
    A.det = ∏ i, upper i i := by
  have hL : (unitLowerMatrix lower).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    simp only [unitLowerMatrix, if_neg (not_lt_of_gt hij), if_neg hij.ne]
  have hU : (upperMatrix upper).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    simp only [upperMatrix, if_neg (not_le_of_gt hij)]
  rw [hLU, Matrix.det_mul, Matrix.det_of_lowerTriangular _ hL, Matrix.det_of_upperTriangular hU]
  simp [unitLowerMatrix, upperMatrix]

end SaariVerification
