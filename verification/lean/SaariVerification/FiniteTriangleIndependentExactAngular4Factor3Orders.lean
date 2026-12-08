import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row0
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row1
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row2
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row3
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row5
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row6
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row7
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row9
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row10
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row11
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row12
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row13
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_factor3_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 3 ^ triangleAngularBoundaryOrder true 3 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor3_row4_0 a ha
  · exact factor3_row4_1 a ha
  · exact factor3_row4_2 a ha
  · exact factor3_row4_3 a ha
  · exact factor3_row4_4 a ha
  · exact factor3_row4_5 a ha
  · exact factor3_row4_6 a ha
  · exact factor3_row4_7 a ha
  · exact one_dvd _
  · exact factor3_row4_9 a ha
  · exact factor3_row4_10 a ha
  · exact factor3_row4_11 a ha
  · exact factor3_row4_12 a ha
  · exact factor3_row4_13 a ha
  · exact factor3_row4_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
