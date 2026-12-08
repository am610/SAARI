import SaariVerification.FiniteTriangleIndependentExactAngular3
import SaariVerification.FiniteTriangleAngularLinearFactors
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g3_linear_factors {R : Type*} [CommRing R] (a : R) (one : Bool) (n : ℕ) (hn : n ≤ 8) :
    (if one then (X - 1 : R[X]) else X) ^
      triangleAngularBoundaryOrder true (if one then 1 else 0) 0 n ∣ (g3 a).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · apply AngularLinearFactor.row_dvd a row3_0 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_1 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_2 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_3 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_4 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_5 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_6 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_7 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row3_8 one
    cases one <;> decide +kernel

end SaariVerification.FiniteTriangleIndependentExactAngular
