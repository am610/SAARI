import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power1

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p3 : List (List ℤ) := [
  [-783, -3240, -4050, 432, 4914, 2916, 2862, 2376, -1566, -3618, -2025, -378],
  [],
  [2619, 10638, 13743, 486, -13986, -11286, -13905, -9666, 6804, 13878, 7425, 1350],
  [],
  [-1728, -6750, -8559, -162, 8559, 6750, 8883, 6426, -4212, -8856, -4752, -864],
  [],
  [27]]

namespace Proof3
def carry : List (List ℤ) := [
  [261361, 1500594, 3489989, 3069894, -2071350, -7497354, -8281553, -6196722, -1088760, 9851312, 15368336, 8586784, -451136, -5767296, -8921856, -7624192, -1618944, 3078144, 3268608, 1490944, 344064, 32768],
  [],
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

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
