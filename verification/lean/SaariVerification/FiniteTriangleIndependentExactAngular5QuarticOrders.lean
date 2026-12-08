import SaariVerification.FiniteTriangleIndependentExactAngular5
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticRow10
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticRow11
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticRow12
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticRow13
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticRow14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g5_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 6 ^ triangleAngularBoundaryOrder true 6 2 n ∣ (g5 a).coeff n := by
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

end SaariVerification.FiniteTriangleIndependentExactAngular
