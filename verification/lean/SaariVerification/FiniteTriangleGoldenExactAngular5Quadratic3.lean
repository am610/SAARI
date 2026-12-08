import SaariVerification.FiniteTriangleGoldenExactAngular5
import SaariVerification.FiniteTriangleGoldenAngularQuadratics

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g5_quadratic_3 {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (φ-1) z 3 ^
      triangleAngularBoundaryOrder false 3 2 n ∣ (g5 φ).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_0 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_1 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_2 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_3 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_4 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_5 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_6 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_7 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_8 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_9 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_10 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_11 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_12 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_13 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row5_14 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
