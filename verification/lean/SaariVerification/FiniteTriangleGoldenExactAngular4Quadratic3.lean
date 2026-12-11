import SaariVerification.FiniteTriangleGoldenExactAngular4
import SaariVerification.FiniteTriangleGoldenAngularQuadratics

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g4_quadratic_3 {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (φ-1) z 3 ^
      triangleAngularBoundaryOrder false 3 1 n ∣ (g4 φ).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_0 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_1 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_2 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_3 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_4 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_5 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_6 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_7 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_8 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_9 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_10 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_11 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_12 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_13 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row4_14 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
