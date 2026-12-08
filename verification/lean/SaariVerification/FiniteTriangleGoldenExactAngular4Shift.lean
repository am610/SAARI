import SaariVerification.FiniteTriangleGoldenExactAngular4
import SaariVerification.FiniteTriangleGoldenAngularShift
import SaariVerification.FiniteTriangleScaleBoundaryWeights

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g4_shift_order {K : Type*} [Field K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 14) :
    (X - C (φ - 1)) ^ triangleAngularBoundaryOrder false 2 1 n ∣ (g4 φ).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularShift.row_dvd φ hφ row4_0 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_1 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_2 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_3 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_4 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_5 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_6 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_7 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_8 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_9 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_10 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_11 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_12 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_13 _ (by decide +kernel)
  · exact GoldenAngularShift.row_dvd φ hφ row4_14 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
