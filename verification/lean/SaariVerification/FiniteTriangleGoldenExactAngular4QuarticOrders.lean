import SaariVerification.FiniteTriangleGoldenExactAngular4
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticRow10
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticRow11
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticRow12
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticRow13
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticRow14

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum false a / triangleChartDen false a)
      (triangleChartZNum false a / triangleChartDen false a) 6 ^ triangleAngularBoundaryOrder false 6 1 n ∣ (g4 a).coeff n := by
  rw [g4, coeff_polynomialOfCoefficients]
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
  · exact quartic_4_10 a ha
  · exact quartic_4_11 a ha
  · exact quartic_4_12 a ha
  · exact quartic_4_13 a ha
  · exact quartic_4_14 a ha

end SaariVerification.FiniteTriangleGoldenExactAngular
