import SaariVerification.FiniteTriangleQuadraticJetReplay
import SaariVerification.GoldenPolynomialIdentity

namespace SaariVerification.GoldenJetRowConversion

open Polynomial QuadraticJetReplay

def scalarRows (l : List ℤ) : BivariateIdentityExpr := .rows (l.map fun c => [c])

def convert : GoldenPolynomialIdentityExpr → BivariateIdentityExpr
  | .coeffs x y => .add (scalarRows x) (.mul (.rows [[0,1]]) (scalarRows y))
  | .add x y => .add (convert x) (convert y)
  | .mul x y => .mul (convert x) (convert y)
  | .pow x n => .pow (convert x) n

private theorem scalarValue {K : Type*} [Field K] (a q : K) (xs : List ℤ) :
    value a q (scalarRows xs) = evaluateCoefficients (Int.castRingHom K) q xs := by
  rw [scalarRows, value_rows]
  induction xs with
  | nil => simp [triangleAngularExactRow, polynomialOfCoefficients, evaluateCoefficients, hornerCoefficients]
  | cons c xs ih =>
    simp only [triangleAngularExactRow, List.map_cons, polynomialOfCoefficients, mul_zero, add_zero,
      eval₂_C, eval_add, eval_C, eval_mul, eval_X, evaluateCoefficients, hornerCoefficients] at *
    rw [ih]

theorem evaluate_convert {K : Type*} [Field K] (a q : K) (p : GoldenPolynomialIdentityExpr) :
    value a q (convert p) = p.evaluateAt (Int.castRingHom K) a q := by
  have hv : value a q (.rows [[0,1]]) = a := by
    rw [value_rows]
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  induction p with
  | coeffs x y => simp only [convert, value_add, value_mul, hv, scalarValue, GoldenPolynomialIdentityExpr.evaluateAt]
  | add x y ih jh => simp only [convert, value_add, ih, jh, GoldenPolynomialIdentityExpr.evaluateAt]
  | mul x y ih jh => simp only [convert, value_mul, ih, jh, GoldenPolynomialIdentityExpr.evaluateAt]
  | pow x n ih => simp only [convert, value_pow, ih, GoldenPolynomialIdentityExpr.evaluateAt]

end SaariVerification.GoldenJetRowConversion
