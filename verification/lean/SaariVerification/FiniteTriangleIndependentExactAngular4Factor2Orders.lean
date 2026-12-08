import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row0
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row1
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row2
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row3
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row5
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row6
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row7
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row8
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row9
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row10
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row11
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row12
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row13
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_factor2_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 2 ^ triangleAngularBoundaryOrder true 2 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact factor2_row4_0 a ha
  · exact factor2_row4_1 a ha
  · exact factor2_row4_2 a ha
  · exact factor2_row4_3 a ha
  · exact one_dvd _
  · exact factor2_row4_5 a ha
  · exact factor2_row4_6 a ha
  · exact factor2_row4_7 a ha
  · exact factor2_row4_8 a ha
  · exact factor2_row4_9 a ha
  · exact factor2_row4_10 a ha
  · exact factor2_row4_11 a ha
  · exact factor2_row4_12 a ha
  · exact factor2_row4_13 a ha
  · exact factor2_row4_14 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
