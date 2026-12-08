import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row0
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row1
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row2
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row3
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row5
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row6
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row7
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row9
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row10
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row11
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row12
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row13
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_factor5_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 5 ^ triangleAngularBoundaryOrder true 5 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor5_row4_0 a ha
  · exact factor5_row4_1 a ha
  · exact factor5_row4_2 a ha
  · exact factor5_row4_3 a ha
  · exact factor5_row4_4 a ha
  · exact factor5_row4_5 a ha
  · exact factor5_row4_6 a ha
  · exact factor5_row4_7 a ha
  · exact one_dvd _
  · exact factor5_row4_9 a ha
  · exact factor5_row4_10 a ha
  · exact factor5_row4_11 a ha
  · exact factor5_row4_12 a ha
  · exact factor5_row4_13 a ha
  · exact factor5_row4_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
