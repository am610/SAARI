import SaariVerification.FiniteTriangleGoldenExactAngular5
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticRow10
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticRow11
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticRow12
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticRow13
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticRow14

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g5_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum false a / triangleChartDen false a)
      (triangleChartZNum false a / triangleChartDen false a) 6 ^ triangleAngularBoundaryOrder false 6 2 n ∣ (g5 a).coeff n := by
  rw [g5, coeff_polynomialOfCoefficients]
  interval_cases n
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact one_dvd _
  · exact quartic_5_10 a ha
  · exact quartic_5_11 a ha
  · exact quartic_5_12 a ha
  · exact quartic_5_13 a ha
  · exact quartic_5_14 a ha

end SaariVerification.FiniteTriangleGoldenExactAngular
