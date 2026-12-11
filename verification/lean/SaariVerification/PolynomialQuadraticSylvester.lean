import SaariVerification.PolynomialSylvesterDeterminant

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

private theorem det_three_entries {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) R).det =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g :=
  Matrix.det_fin_three _

/-- The first angular resultant is the determinant for two degree-two
polynomials. This formula also applies when a leading coefficient is zero. -/
theorem polynomialSylvester_det_quadratics {R : Type*} [CommRing R]
    (p q : R[X]) (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) :
    (polynomialSylvesterMatrix p q 2 2).det =
      (p.coeff 0 * q.coeff 2 - p.coeff 2 * q.coeff 0) ^ 2 -
        (p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0) * (p.coeff 1 * q.coeff 2 - p.coeff 2 * q.coeff 1) := by
  have hp₃ : p.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide))
  have hq₃ : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide))
  let A : Matrix (Fin 4) (Fin 4) R :=
    !![p.coeff 0, p.coeff 1, p.coeff 2, 0;
       0, p.coeff 0, p.coeff 1, p.coeff 2;
       q.coeff 0, q.coeff 1, q.coeff 2, 0;
       0, q.coeff 0, q.coeff 1, q.coeff 2]
  have hMatrix : polynomialSylvesterMatrix p q 2 2 = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, polynomialSylvesterMatrix, coeff_X_pow_mul', hp₃, hq₃]
  have minorZero : A.submatrix Fin.succ ((0 : Fin 4).succAbove) =
      !![p.coeff 0, p.coeff 1, p.coeff 2;
         q.coeff 1, q.coeff 2, 0;
         q.coeff 0, q.coeff 1, q.coeff 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minorOne : A.submatrix Fin.succ ((1 : Fin 4).succAbove) =
      !![0, p.coeff 1, p.coeff 2;
         q.coeff 0, q.coeff 2, 0;
         0, q.coeff 1, q.coeff 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have minorTwo : A.submatrix Fin.succ ((2 : Fin 4).succAbove) =
      !![0, p.coeff 0, p.coeff 2;
         q.coeff 0, q.coeff 1, 0;
         0, q.coeff 0, q.coeff 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hMatrix, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 : R) ^ 0 * p.coeff 0 * (A.submatrix Fin.succ ((0 : Fin 4).succAbove)).det +
    ((-1 : R) ^ 1 * p.coeff 1 * (A.submatrix Fin.succ ((1 : Fin 4).succAbove)).det +
    ((-1 : R) ^ 2 * p.coeff 2 * (A.submatrix Fin.succ ((2 : Fin 4).succAbove)).det +
    ((-1 : R) ^ 3 * 0 * (A.submatrix Fin.succ ((3 : Fin 4).succAbove)).det + 0))) = _
  rw [minorZero, minorOne, minorTwo]
  simp only [det_three_entries]
  ring

end SaariVerification
