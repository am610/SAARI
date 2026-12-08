import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleAngularLinearFactors
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g4_linear_factors {R : Type*} [CommRing R] (a : R) (one : Bool) (n : ℕ) (hn : n ≤ 14) :
    (if one then (X - 1 : R[X]) else X) ^
      triangleAngularBoundaryOrder true (if one then 1 else 0) 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · apply AngularLinearFactor.row_dvd a row4_0 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_1 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_2 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_3 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_4 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_5 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_6 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_7 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_8 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_9 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_10 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_11 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_12 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_13 one
    cases one <;> decide +kernel
  · apply AngularLinearFactor.row_dvd a row4_14 one
    cases one <;> decide +kernel

end SaariVerification.FiniteTriangleIndependentExactAngular
