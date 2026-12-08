import SaariVerification.FiniteTriangleIndependentExactAngularFactor5Power1

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor5

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p2 : List (List ℤ) := [
  [291, 1182, 1527, 54, -1554, -1254, -1545, -1074, 756, 1542, 825, 150],
  [-1164, -4728, -6108, -216, 6216, 5016, 6180, 4296, -3024, -6168, -3300, -600],
  [1548, 6228, 8010, 252, -8118, -6516, -8154, -5724, 3960, 8136, 4356, 792],
  [-768, -3000, -3804, -72, 3804, 3000, 3948, 2856, -1872, -3936, -2112, -384],
  [9]]

namespace Proof2
def carry : List (List ℤ) := [
  [-3805, -7988, -4156, 7616, 4720, 6464, 8128, -1024, -7936, -5120, -1024],
  [15220, 31952, 16624, -30464, -18880, -25856, -32512, 4096, 31744, 20480, 4096],
  [-15220, -31952, -16624, 30464, 18880, 25856, 32512, -4096, -31744, -20480, -4096],
  [],
  []]

end Proof2
open Proof2

theorem power2 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p2 = (triangleAngularExactRow a p1)^2 := by
  have he := AngularPackedRow.product true a ha p2 p1 [[1]] carry 1 2 5 (2 ^ 27)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^1)^2 = x^2 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power1 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor5
