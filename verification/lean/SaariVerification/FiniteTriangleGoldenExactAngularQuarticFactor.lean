import SaariVerification.FiniteTriangleAngularPackedRows

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def quarticNumerator : List (List ℤ) := [
  [6, -3],
  [-4],
  [10, -2],
  [0, -4],
  [3]]

theorem quartic_numerator {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a quarticNumerator = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor (triangleChartTNum false a / triangleChartDen false a)
      (triangleChartZNum false a / triangleChartDen false a) 6 :=
  AngularPackedRow.normalized false a ha 6 quarticNumerator 3 (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenExactAngular
