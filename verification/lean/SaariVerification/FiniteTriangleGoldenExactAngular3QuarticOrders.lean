import SaariVerification.FiniteTriangleGoldenExactAngular3
import SaariVerification.FiniteTriangleGoldenExactAngular3QuarticRow6
import SaariVerification.FiniteTriangleGoldenExactAngular3QuarticRow7
import SaariVerification.FiniteTriangleGoldenExactAngular3QuarticRow8

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g3_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 8) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum false a / triangleChartDen false a)
      (triangleChartZNum false a / triangleChartDen false a) 6 ^ triangleAngularBoundaryOrder false 6 0 n ∣ (g3 a).coeff n := by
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

end SaariVerification.FiniteTriangleGoldenExactAngular
