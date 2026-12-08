import SaariVerification.FiniteTriangleIndependentQuadraticInputBoundary
import SaariVerification.FiniteTriangleAngularNumeratorFactor
import SaariVerification.FiniteTriangleAngularPackedRows
import SaariVerification.FiniteTriangleIndependentExactAngularQuarticFactor
import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power1
import SaariVerification.FiniteTriangleIndependentExactAngularFactor4Power1
import SaariVerification.FiniteTriangleIndependentExactAngularFactor5Power1

namespace SaariVerification.FiniteTriangleIndependentQuadraticInput

open Polynomial QuadraticJetReplay

theorem boundaryRows_ne_zero {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    let t := triangleChartTNum true a / triangleChartDen true a
    let z := triangleChartZNum true a / triangleChartDen true a
    (finiteTriangleScaleBoundary t z).eval q ≠ 0 → (triangleAngularExactRow a boundaryRows).eval q ≠ 0 := by
  intro t z hb
  have hn := triangleJetAngularFactor_ne_zero t z q hb
  have h0 : (triangleAngularExactRow a factor0).eval q ≠ 0 := by
    have h := hn 0
    change ((X : K[X])).eval q ≠ 0 at h
    simpa [factor0, triangleAngularExactRow, polynomialOfCoefficients, sub_eq_add_neg, add_comm] using h
  have h1 : (triangleAngularExactRow a factor1).eval q ≠ 0 := by
    have h := hn 1
    change ((X - 1 : K[X])).eval q ≠ 0 at h
    simpa [factor1, triangleAngularExactRow, polynomialOfCoefficients, sub_eq_add_neg, add_comm] using h
  have h3 : (triangleAngularExactRow a factor3).eval q ≠ 0 := by
    have he : triangleAngularExactRow a factor3 = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 3 :=
      FiniteTriangleIndependentExactAngular.Factor3.normalized a ha
    rw [he, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (hn 3)
  have h4 : (triangleAngularExactRow a factor4).eval q ≠ 0 := by
    have he : triangleAngularExactRow a factor4 = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 4 :=
      FiniteTriangleIndependentExactAngular.Factor4.normalized a ha
    rw [he, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (hn 4)
  have h5 : (triangleAngularExactRow a factor5).eval q ≠ 0 := by
    have he : triangleAngularExactRow a factor5 = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 5 :=
      FiniteTriangleIndependentExactAngular.Factor5.normalized a ha
    rw [he, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (hn 5)
  have h6 : (triangleAngularExactRow a factor6).eval q ≠ 0 := by
    have he : triangleAngularExactRow a factor6 = C ((9 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 6 :=
      FiniteTriangleIndependentExactAngular.quartic_numerator a ha
    rw [he, eval_mul, eval_C]
    exact mul_ne_zero (by norm_num) (hn 6)
  have h := boundary_identity a q ha
  rw [value_rows] at h
  rw [h]
  simp only [boundaryExpression, value_mul, value_pow, value_scalar]
  simp only [value_rows, Int.cast_one]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (one_ne_zero : (1 : K) ≠ 0) (pow_ne_zero 2 h0)) (pow_ne_zero 2 h1)) (pow_ne_zero 8 h3)) (pow_ne_zero 8 h4)) (pow_ne_zero 8 h5)) (pow_ne_zero 1 h6))

end SaariVerification.FiniteTriangleIndependentQuadraticInput
