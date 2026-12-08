import SaariVerification.FiniteTriangleIndependentExactAngular3
import SaariVerification.FiniteTriangleIndependentExactAngular3QuarticRow6
import SaariVerification.FiniteTriangleIndependentExactAngular3QuarticRow7
import SaariVerification.FiniteTriangleIndependentExactAngular3QuarticRow8

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g3_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 6 ^ triangleAngularBoundaryOrder true 6 0 n ∣ (g3 a).coeff n := by
  rw [g3, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact quartic_3_6 a ha
  · exact quartic_3_7 a ha
  · exact quartic_3_8 a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
