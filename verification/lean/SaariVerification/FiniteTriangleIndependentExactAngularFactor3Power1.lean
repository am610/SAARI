import SaariVerification.FiniteTriangleAngularPackedRows

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p1 : List (List ℤ) := [
  [-64, -250, -317, -6, 317, 250, 329, 238, -156, -328, -176, -32],
  [],
  [3]]

theorem normalized {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p1 = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 3 :=
  AngularPackedRow.normalized true a ha 3 p1 3 (by decide +kernel)

theorem power1 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p1 = (triangleAngularExactRow a p1)^1 := (pow_one _).symm

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
