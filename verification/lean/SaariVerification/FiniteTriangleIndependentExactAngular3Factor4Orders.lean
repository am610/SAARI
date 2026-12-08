import SaariVerification.FiniteTriangleIndependentExactAngular3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row0
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row1
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row2
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row5
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row6
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row7
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Row8

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g3_factor4_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 4 ^ triangleAngularBoundaryOrder true 4 0 n ∣ (g3 a).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor4_row3_0 a ha
  · exact factor4_row3_1 a ha
  · exact factor4_row3_2 a ha
  · exact factor4_row3_3 a ha
  · exact one_dvd _
  · exact factor4_row3_5 a ha
  · exact factor4_row3_6 a ha
  · exact factor4_row3_7 a ha
  · exact factor4_row3_8 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
