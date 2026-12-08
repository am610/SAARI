import SaariVerification.BezoutPolynomialCertificate
import SaariVerification.PolynomialSylvesterDeterminant
import SaariVerification.MatrixDeterminantReplay

namespace SaariVerification

open Polynomial

def hornerCoefficients {R : Type*} [Semiring R] (x : R) : List R → R
  | [] => 0
  | c :: cs => c + x * hornerCoefficients x cs

theorem eval_polynomialOfCoefficients {R : Type*} [CommSemiring R] (x : R) (cs : List R) :
    (polynomialOfCoefficients cs).eval x = hornerCoefficients x cs := by
  induction cs with
  | nil => simp [polynomialOfCoefficients, hornerCoefficients]
  | cons c cs ih => simp [polynomialOfCoefficients, hornerCoefficients, ih]

theorem natDegree_polynomialOfCoefficients_le {R : Type*} [CommSemiring R]
    (cs : List R) (d : ℕ) (h : cs.length ≤ d + 1) :
    (polynomialOfCoefficients cs).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_polynomialOfCoefficients, List.getD_eq_default _ _ (by omega)]

/-- The row lists are in angular order, with each row in scale order. -/
noncomputable def bivariateOfCoefficientRows {R : Type*} [CommSemiring R] (rows : List (List R)) : R[X][X] :=
  polynomialOfCoefficients (rows.map polynomialOfCoefficients)

theorem eval_bivariateOfCoefficientRows {R : Type*} [CommSemiring R] (rows : List (List R)) (h ℓ : R) :
    (bivariateOfCoefficientRows rows).eval₂ (evalRingHom h) ℓ =
      hornerCoefficients ℓ (rows.map (hornerCoefficients h)) := by
  rw [← eval_map]
  simp only [bivariateOfCoefficientRows, map_polynomialOfCoefficients, List.map_map,
    eval_polynomialOfCoefficients, Function.comp_def, coe_evalRingHom]

theorem coeff_bivariateOfCoefficientRows {R : Type*} [CommSemiring R] (rows : List (List R)) (i : ℕ) :
    (bivariateOfCoefficientRows rows).coeff i = polynomialOfCoefficients (rows.getD i []) := by
  rw [bivariateOfCoefficientRows, coeff_polynomialOfCoefficients]
  by_cases hi : i < rows.length
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
      List.getElem_map, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa only [List.length_map] using le_of_not_gt hi),
      List.getD_eq_default _ _ (le_of_not_gt hi)]
    rfl

def shiftedCoefficientMatrix {K : Type*} [Zero K] (p q : List K) (m n : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) K := fun i j =>
  if (i : ℕ) < n then
    if (i : ℕ) ≤ (j : ℕ) then p.getD ((j : ℕ) - (i : ℕ)) 0 else 0
  else
    if (i : ℕ) - n ≤ (j : ℕ) then q.getD ((j : ℕ) - ((i : ℕ) - n)) 0 else 0

theorem shiftedCoefficientMatrix_eq {K : Type*} [CommRing K] (p q : List K) (m n : ℕ) :
    shiftedCoefficientMatrix p q m n =
      polynomialSylvesterMatrix (polynomialOfCoefficients p) (polynomialOfCoefficients q) m n := by
  ext i j
  change _ = if (i : ℕ) < n then (X ^ (i : ℕ) * polynomialOfCoefficients p).coeff j
    else (X ^ ((i : ℕ) - n) * polynomialOfCoefficients q).coeff j
  simp only [shiftedCoefficientMatrix, coeff_X_pow_mul', coeff_polynomialOfCoefficients]

end SaariVerification
