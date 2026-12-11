import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row0
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row1
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row2
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row3
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row5
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row6
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row7
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row9
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row10
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row11
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row12
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row13
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_factor4_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 4 ^ triangleAngularBoundaryOrder true 4 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor4_row4_0 a ha
  · exact factor4_row4_1 a ha
  · exact factor4_row4_2 a ha
  · exact factor4_row4_3 a ha
  · exact factor4_row4_4 a ha
  · exact factor4_row4_5 a ha
  · exact factor4_row4_6 a ha
  · exact factor4_row4_7 a ha
  · exact one_dvd _
  · exact factor4_row4_9 a ha
  · exact factor4_row4_10 a ha
  · exact factor4_row4_11 a ha
  · exact factor4_row4_12 a ha
  · exact factor4_row4_13 a ha
  · exact factor4_row4_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
