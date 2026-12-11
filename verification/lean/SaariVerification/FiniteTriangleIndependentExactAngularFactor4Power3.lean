import SaariVerification.FiniteTriangleIndependentExactAngularFactor4Power1

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor4

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p3 : List (List ℤ) := [
  [783, 3240, 4050, -432, -4914, -2916, -2862, -2376, 1566, 3618, 2025, 378],
  [-5238, -21276, -27486, -972, 27972, 22572, 27810, 19332, -13608, -27756, -14850, -2700],
  [9531, 37638, 47979, 1134, -48222, -38286, -49437, -35370, 23652, 49302, 26433, 4806],
  [-7128, -27000, -34236, -648, 34236, 27000, 35532, 25704, -16848, -35424, -19008, -3456],
  [2052, 6750, 8559, 162, -8559, -6750, -8883, -6426, 4212, 8856, 4752, 864],
  [-162],
  [27]]

namespace Proof3
def carry : List (List ℤ) := [
  [-261361, -1500594, -3489989, -3069894, 2071350, 7497354, 8281553, 6196722, 1088760, -9851312, -15368336, -8586784, 451136, 5767296, 8921856, 7624192, 1618944, -3078144, -3268608, -1490944, -344064, -32768],
  [68490, 143784, 74808, -137088, -84960, -116352, -146304, 18432, 142848, 92160, 18432],
  [-34245, -71892, -37404, 68544, 42480, 58176, 73152, -9216, -71424, -46080, -9216],
  [],
  [],
  [],
  []]

end Proof3
open Proof3

theorem power3 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p3 = (triangleAngularExactRow a p1)^3 := by
  have he := AngularPackedRow.product true a ha p3 p1 p1 carry 1 2 7 (2 ^ 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hp (x : K[X]) : (x^1)^2*x = x^3 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2 * triangleAngularExactRow a p1) (power1 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor4
