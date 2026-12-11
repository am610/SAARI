import SaariVerification.CoefficientListArithmetic

namespace SaariVerification

open Polynomial CoefficientList

private theorem horner_polynomial {R : Type*} [CommSemiring R] (cs : List R) :
    hornerCoefficients (X : R[X]) (cs.map C) = polynomialOfCoefficients cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [hornerCoefficients, polynomialOfCoefficients, List.map_cons, ih]

theorem polynomialOfCoefficients_listAdd {R : Type*} [CommSemiring R] (as bs : List R) :
    polynomialOfCoefficients (CoefficientList.add (· + ·) as bs) =
      polynomialOfCoefficients as + polynomialOfCoefficients bs := by
  simpa only [horner_polynomial] using
    horner_map_add (· + ·) C (fun _ _ => C_add) (X : R[X]) as bs

theorem polynomialOfCoefficients_listMul {R : Type*} [CommSemiring R] (as bs : List R) :
    polynomialOfCoefficients (CoefficientList.mul (· + ·) (· * ·) 0 as bs) =
      polynomialOfCoefficients as * polynomialOfCoefficients bs := by
  simpa only [horner_polynomial] using
    horner_map_mul (· + ·) (· * ·) 0 C (fun _ _ => C_add) (fun _ _ => C_mul) C_0 (X : R[X]) as bs

theorem polynomialOfCoefficients_listTrim {R : Type*} [CommSemiring R] [DecidableEq R] (as : List R) :
    polynomialOfCoefficients (CoefficientList.trim 0 as) = polynomialOfCoefficients as := by
  simpa only [horner_polynomial] using horner_map_trim 0 C C_0 (X : R[X]) as

def zeroSpacedCoefficients {G : Type*} [Zero G] (gap : ℕ) : List G → List G
  | [] => []
  | c :: cs => c :: (List.replicate gap 0 ++ zeroSpacedCoefficients gap cs)

private theorem zeroPaddedPolynomial {R : Type*} [CommSemiring R] (gap : ℕ) (cs : List R) :
    polynomialOfCoefficients (List.replicate gap 0 ++ cs) = X ^ gap * polynomialOfCoefficients cs := by
  induction gap with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, polynomialOfCoefficients, C_0, zero_add, ih, pow_succ']
    rw [mul_assoc]

theorem polynomialOfCoefficients_zeroSpaced {R : Type*} [CommSemiring R] (gap : ℕ) (cs : List R) :
    polynomialOfCoefficients (zeroSpacedCoefficients gap cs) =
      expand R (gap + 1) (polynomialOfCoefficients cs) := by
  induction cs with
  | nil => simp [zeroSpacedCoefficients, polynomialOfCoefficients]
  | cons c cs ih =>
    simp only [zeroSpacedCoefficients, polynomialOfCoefficients, map_add, map_mul,
      expand_C, expand_X, zeroPaddedPolynomial, ih, pow_succ', mul_assoc]

end SaariVerification
