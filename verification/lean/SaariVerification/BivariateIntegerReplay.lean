import SaariVerification.CoefficientListArithmetic
import SaariVerification.PolynomialCoefficientBound

namespace SaariVerification

open Polynomial

namespace CoefficientList

private theorem horner_polynomial (cs : List ℤ) :
    hornerCoefficients (X : ℤ[X]) (cs.map C) = polynomialOfCoefficients cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [hornerCoefficients, polynomialOfCoefficients, List.map_cons, ih]

theorem polynomialOfCoefficients_intAdd (as bs : List ℤ) :
    polynomialOfCoefficients (intAdd as bs) = polynomialOfCoefficients as + polynomialOfCoefficients bs := by
  simpa only [horner_polynomial] using
    horner_map_add (· + ·) C (fun _ _ => C_add) (X : ℤ[X]) as bs

theorem polynomialOfCoefficients_intMul (as bs : List ℤ) :
    polynomialOfCoefficients (intMul as bs) = polynomialOfCoefficients as * polynomialOfCoefficients bs := by
  simpa only [horner_polynomial] using
    horner_map_mul (· + ·) (· * ·) 0 C (fun _ _ => C_add) (fun _ _ => C_mul) C_0 (X : ℤ[X]) as bs

theorem polynomialOfCoefficients_trim (as : List ℤ) :
    polynomialOfCoefficients (trim 0 as) = polynomialOfCoefficients as := by
  simpa only [horner_polynomial] using horner_map_trim 0 C C_0 (X : ℤ[X]) as

end CoefficientList

open CoefficientList

/-- The total of absolute values across all input coefficient lists. -/
def coefficientRowsAbsBound (rows : List (List ℤ)) : ℕ :=
  (rows.map (fun cs => (cs.map Int.natAbs).sum)).sum

private theorem getD_absBound (rows : List (List ℤ)) (i : ℕ) :
    ((rows.getD i []).map Int.natAbs).sum ≤ coefficientRowsAbsBound rows := by
  induction rows generalizing i with
  | nil => simp [coefficientRowsAbsBound]
  | cons cs rows ih =>
    cases i with
    | zero => simp [coefficientRowsAbsBound]
    | succ i =>
      exact (ih i).trans (Nat.le_add_left _ _)

private theorem coeff_bivariate_absBound (rows : List (List ℤ)) (i : ℕ) :
    coefficientAbsSum ((bivariateOfCoefficientRows rows).coeff i) ≤ coefficientRowsAbsBound rows := by
  rw [coeff_bivariateOfCoefficientRows]
  exact (coefficientAbsSum_polynomialOfCoefficients_le _).trans (getD_absBound rows i)

private theorem coeff_bivariate_product_absBound (as bs : List (List ℤ)) (i : ℕ) :
    coefficientAbsSum ((bivariateOfCoefficientRows as * bivariateOfCoefficientRows bs).coeff i) ≤
      (i + 1) * (coefficientRowsAbsBound as * coefficientRowsAbsBound bs) := by
  rw [coeff_mul]
  refine (coefficientAbsSum_sum_le _ _).trans ?_
  have h (j : ℕ × ℕ) :
      coefficientAbsSum ((bivariateOfCoefficientRows as).coeff j.1 * (bivariateOfCoefficientRows bs).coeff j.2) ≤
        coefficientRowsAbsBound as * coefficientRowsAbsBound bs :=
    (coefficientAbsSum_mul_le _ _).trans
      (Nat.mul_le_mul (coeff_bivariate_absBound as _) (coeff_bivariate_absBound bs _))
  refine (Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_id]

private theorem bivariateOfCoefficientRows_map_eval (rows : List (List ℤ)) (B : ℤ) :
    (bivariateOfCoefficientRows rows).map (evalRingHom B) =
      polynomialOfCoefficients (rows.map (hornerCoefficients B)) := by
  simp only [bivariateOfCoefficientRows, map_polynomialOfCoefficients, List.map_map, Function.comp_def,
    coe_evalRingHom, eval_polynomialOfCoefficients]

private theorem bivariateOfCoefficientRows_degree (rows : List (List ℤ)) (m : ℕ) (h : rows.length ≤ m + 1) :
    (bivariateOfCoefficientRows rows).natDegree ≤ m :=
  natDegree_polynomialOfCoefficients_le _ m (by simpa only [List.length_map] using h)

/-- Certify a two-product bivariate identity with one integer
evaluation of the inner variable. The ratio coefficients are retained
separately throughout the integer check. -/
theorem bivariate_two_product_eq_of_replay (as bs cs ds rhs : List (List ℤ))
    (m₀ m₁ m₂ m₃ m : ℕ)
    (ha : as.length ≤ m₀ + 1) (hb : bs.length ≤ m₁ + 1)
    (hc : cs.length ≤ m₂ + 1) (hd : ds.length ≤ m₃ + 1)
    (hLeft : m₀ + m₁ ≤ m) (hRight : m₂ + m₃ ≤ m) (hr : rhs.length ≤ m + 1)
    (B : ℤ) (hB : B ≠ 0)
    (hBound : (m + 1) * (coefficientRowsAbsBound as * coefficientRowsAbsBound bs +
      coefficientRowsAbsBound cs * coefficientRowsAbsBound ds) + coefficientRowsAbsBound rhs < B.natAbs)
    (hEval : trim 0 (intAdd (intMul (as.map (hornerCoefficients B)) (bs.map (hornerCoefficients B)))
      (intMul (cs.map (hornerCoefficients B)) (ds.map (hornerCoefficients B)))) = rhs.map (hornerCoefficients B)) :
    bivariateOfCoefficientRows as * bivariateOfCoefficientRows bs +
        bivariateOfCoefficientRows cs * bivariateOfCoefficientRows ds = bivariateOfCoefficientRows rhs := by
  have hL : (bivariateOfCoefficientRows as * bivariateOfCoefficientRows bs +
      bivariateOfCoefficientRows cs * bivariateOfCoefficientRows ds).natDegree ≤ m := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans ((Nat.add_le_add (bivariateOfCoefficientRows_degree as _ ha)
        (bivariateOfCoefficientRows_degree bs _ hb)).trans hLeft)
    · exact natDegree_mul_le.trans ((Nat.add_le_add (bivariateOfCoefficientRows_degree cs _ hc)
        (bivariateOfCoefficientRows_degree ds _ hd)).trans hRight)
  have hR := bivariateOfCoefficientRows_degree rhs m hr
  have hMap := congrArg (polynomialOfCoefficients (R := ℤ)) hEval
  simp only [polynomialOfCoefficients_trim, polynomialOfCoefficients_intAdd, polynomialOfCoefficients_intMul,
    ← bivariateOfCoefficientRows_map_eval, ← Polynomial.map_mul, ← Polynomial.map_add] at hMap
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ m
  · apply intPolynomial_eq_of_absSum_eval hB
    · rw [coeff_add]
      refine ((Nat.add_le_add (coefficientAbsSum_add_le _ _) (coeff_bivariate_absBound rhs i))).trans_lt ?_
      refine (Nat.add_le_add_right (Nat.add_le_add (coeff_bivariate_product_absBound as bs i)
        (coeff_bivariate_product_absBound cs ds i)) _).trans_lt ?_
      rw [← Nat.mul_add]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : i + 1 ≤ m + 1)) _).trans_lt hBound
    · have h := congrArg (fun P : ℤ[X] => P.coeff i) hMap
      simpa only [coeff_map, coe_evalRingHom] using h
  · rw [coeff_eq_zero_of_natDegree_lt (hL.trans_lt (Nat.lt_of_not_ge hi)),
        coeff_eq_zero_of_natDegree_lt (hR.trans_lt (Nat.lt_of_not_ge hi))]

/-- Replay an integer polynomial product at a base exceeding the
combined absolute coefficient bounds. -/
theorem polynomial_factorProduct_eq_of_replay (factors : List (List ℤ)) (rhs : List ℤ)
    (B : ℤ) (hB : B ≠ 0)
    (hBound : (factors.map (fun p => (p.map Int.natAbs).sum)).prod + (rhs.map Int.natAbs).sum < B.natAbs)
    (hEval : (factors.map (hornerCoefficients B)).prod = hornerCoefficients B rhs) :
    (factors.map polynomialOfCoefficients).prod = polynomialOfCoefficients rhs := by
  apply intPolynomial_eq_of_absSum_eval hB
  · have hProduct : coefficientAbsSum (factors.map polynomialOfCoefficients).prod ≤
        (factors.map (fun p => (p.map Int.natAbs).sum)).prod := by
      clear hBound hEval
      induction factors with
      | nil => simp only [List.map_nil, List.prod_nil, ← C_1, coefficientAbsSum_C]; rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (coefficientAbsSum_mul_le _ _).trans
          (Nat.mul_le_mul (coefficientAbsSum_polynomialOfCoefficients_le _) ih)
    exact (Nat.add_le_add hProduct (coefficientAbsSum_polynomialOfCoefficients_le _)).trans_lt hBound
  · change evalRingHom B _ = _
    simpa only [map_list_prod, List.map_map, Function.comp_def, coe_evalRingHom,
      eval_polynomialOfCoefficients] using hEval

end SaariVerification
