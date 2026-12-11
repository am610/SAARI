import SaariVerification.FiniteTriangleIndependentExactAngular5
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row0
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row1
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row2
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row3
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row4
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row5
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row6
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row7
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row9
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row10
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row11
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row12
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row13
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g5_factor4_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 4 ^ triangleAngularBoundaryOrder true 4 2 n ∣ (g5 a).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor4_row5_0 a ha
  · exact factor4_row5_1 a ha
  · exact factor4_row5_2 a ha
  · exact factor4_row5_3 a ha
  · exact factor4_row5_4 a ha
  · exact factor4_row5_5 a ha
  · exact factor4_row5_6 a ha
  · exact factor4_row5_7 a ha
  · exact one_dvd _
  · exact factor4_row5_9 a ha
  · exact factor4_row5_10 a ha
  · exact factor4_row5_11 a ha
  · exact factor4_row5_12 a ha
  · exact factor4_row5_13 a ha
  · exact factor4_row5_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
