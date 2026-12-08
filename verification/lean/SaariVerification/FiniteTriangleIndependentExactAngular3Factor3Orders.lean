import SaariVerification.FiniteTriangleIndependentExactAngular3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row0
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row1
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row2
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row3
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row5
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row6
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row7
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Row8

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g3_factor3_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 3 ^ triangleAngularBoundaryOrder true 3 0 n ∣ (g3 a).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor3_row3_0 a ha
  · exact factor3_row3_1 a ha
  · exact factor3_row3_2 a ha
  · exact factor3_row3_3 a ha
  · exact one_dvd _
  · exact factor3_row3_5 a ha
  · exact factor3_row3_6 a ha
  · exact factor3_row3_7 a ha
  · exact factor3_row3_8 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
