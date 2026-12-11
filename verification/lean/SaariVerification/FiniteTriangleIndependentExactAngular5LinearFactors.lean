import SaariVerification.FiniteTriangleIndependentExactAngular5
import SaariVerification.FiniteTriangleAngularLinearFactors
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g5_linear_factors {R : Type*} [CommRing R] (a : R) (one : Bool) (n : ℕ) (hn : n ≤ 14) :
    (if one then (X - 1 : R[X]) else X) ^
      triangleAngularBoundaryOrder true (if one then 1 else 0) 2 n ∣ (g5 a).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · apply AngularLinearFactor.row_dvd a row5_0 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_1 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_2 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_3 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_4 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_5 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_6 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_7 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_8 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_9 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_10 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_11 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_12 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_13 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row5_14 one
    cases one <;> decide +kernel

end SaariVerification.FiniteTriangleIndependentExactAngular
