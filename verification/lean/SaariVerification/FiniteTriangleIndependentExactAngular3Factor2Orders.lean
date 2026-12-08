import SaariVerification.FiniteTriangleIndependentExactAngular3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row0
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row1
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row4
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row6
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Row7

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g3_factor2_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 2 ^ triangleAngularBoundaryOrder true 2 0 n ∣ (g3 a).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor2_row3_0 a ha
  · exact factor2_row3_1 a ha
  · exact one_dvd _
  · exact factor2_row3_3 a ha
  · exact factor2_row3_4 a ha
  · exact one_dvd _
  · exact factor2_row3_6 a ha
  · exact factor2_row3_7 a ha
  · exact one_dvd _

end SaariVerification.FiniteTriangleIndependentExactAngular
