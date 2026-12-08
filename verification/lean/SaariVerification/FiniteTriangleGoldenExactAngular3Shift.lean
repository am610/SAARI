import SaariVerification.FiniteTriangleGoldenExactAngular3
import SaariVerification.FiniteTriangleGoldenAngularShift
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g3_shift_order {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 8) :
    (X - C (φ - 1)) ^ triangleAngularBoundaryOrder false 2 0 n ∣ (g3 φ).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularShift.row_dvd φ hφ row3_0 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_1 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_2 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_3 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_4 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_5 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_6 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_7 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row3_8 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
