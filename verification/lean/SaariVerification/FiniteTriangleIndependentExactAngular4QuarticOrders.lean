import SaariVerification.FiniteTriangleIndependentExactAngular4
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticRow10
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticRow11
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticRow12
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticRow13
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticRow14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

theorem g4_quartic_orders {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (n : ℕ) (hn : n ≤ 14) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 6 ^ triangleAngularBoundaryOrder true 6 1 n ∣ (g4 a).coeff n := by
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

end SaariVerification.FiniteTriangleIndependentExactAngular
