import SaariVerification.FiniteTriangleIndependentQuarticFormula

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def quarticNumerator : List (List ℤ) := [
  [291, 1182, 1527, 54, -1554, -1254, -1545, -1074, 756, 1542, 825, 150],
  [-644, -2576, -3304, -96, 3340, 2672, 3376, 2384, -1632, -3368, -1804, -328],
  [528, 2076, 2670, 84, -2706, -2172, -2718, -1908, 1320, 2712, 1452, 264],
  [-268, -1000, -1268, -24, 1268, 1000, 1316, 952, -624, -1312, -704, -128],
  [9]]

theorem quartic_numerator {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a quarticNumerator = C ((9 : ℤ) : K) * finiteTriangleScaleBoundaryFactor (triangleChartTNum true a / triangleChartDen true a)
      (triangleChartZNum true a / triangleChartDen true a) 6 :=
  independent_quartic_numerator a ha

end SaariVerification.FiniteTriangleIndependentExactAngular
