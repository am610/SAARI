import SaariVerification.FiniteTriangleIndependentExactAngular5
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row0
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row1
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row2
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row3
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row4
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row5
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row6
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row7
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row9
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row10
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row11
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row12
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row13
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g5_factor3_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 3 ^ triangleAngularBoundaryOrder true 3 2 n ∣ (g5 a).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor3_row5_0 a ha
  · exact factor3_row5_1 a ha
  · exact factor3_row5_2 a ha
  · exact factor3_row5_3 a ha
  · exact factor3_row5_4 a ha
  · exact factor3_row5_5 a ha
  · exact factor3_row5_6 a ha
  · exact factor3_row5_7 a ha
  · exact one_dvd _
  · exact factor3_row5_9 a ha
  · exact factor3_row5_10 a ha
  · exact factor3_row5_11 a ha
  · exact factor3_row5_12 a ha
  · exact factor3_row5_13 a ha
  · exact factor3_row5_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
