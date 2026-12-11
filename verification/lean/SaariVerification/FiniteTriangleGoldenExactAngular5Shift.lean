import SaariVerification.FiniteTriangleGoldenExactAngular5
import SaariVerification.FiniteTriangleGoldenAngularShift
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g5_shift_order {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 14) :
    (X - C (φ - 1)) ^ triangleAngularBoundaryOrder false 2 2 n ∣ (g5 φ).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularShift.row_dvd φ hφ row5_0 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_1 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_2 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_3 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_4 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_5 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_6 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_7 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_8 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_9 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_10 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_11 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_12 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_13 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row5_14 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
