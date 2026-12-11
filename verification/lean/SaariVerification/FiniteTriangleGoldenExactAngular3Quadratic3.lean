import SaariVerification.FiniteTriangleGoldenExactAngular3
import SaariVerification.FiniteTriangleGoldenAngularQuadratics

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g3_quadratic_3 {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (φ-1) z 3 ^
      triangleAngularBoundaryOrder false 3 0 n ∣ (g3 φ).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_0 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_1 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_2 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_3 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_4 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_5 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_6 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_7 _ (by decide +kernel)
  · exact GoldenAngularQuadratic.row_dvd φ z hφ 0 row3_8 _ (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
