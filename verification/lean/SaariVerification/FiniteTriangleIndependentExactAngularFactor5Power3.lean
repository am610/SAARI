import SaariVerification.FiniteTriangleIndependentExactAngularFactor5Power1

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor5

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p3 : List (List ℤ) := [
  [783, 3240, 4050, -432, -4914, -2916, -2862, -2376, 1566, 3618, 2025, 378],
  [-4698, -19440, -24300, 2592, 29484, 17496, 17172, 14256, -9396, -21708, -12150, -2268],
  [12015, 49518, 62343, -4698, -72954, -46278, -48249, -38178, 25596, 57294, 31725, 5886],
  [-16740, -68472, -87372, 1512, 95256, 68472, 78516, 57672, -39744, -84456, -45900, -8424],
  [12204, 49302, 63531, 2106, -64503, -51894, -64503, -45090, 31428, 64368, 34452, 6264],
  [-3456, -13500, -17118, -324, 17118, 13500, 17766, 12852, -8424, -17712, -9504, -1728],
  [27]]

namespace Proof3
def carry : List (List ℤ) := [
  [-261361, -1500594, -3489989, -3069894, 2071350, 7497354, 8281553, 6196722, 1088760, -9851312, -15368336, -8586784, 451136, 5767296, 8921856, 7624192, 1618944, -3078144, -3268608, -1490944, -344064, -32768],
  [1568166, 9003564, 20939934, 18419364, -12428100, -44984124, -49689318, -37180332, -6532560, 59107872, 92210016, 51520704, -2706816, -34603776, -53531136, -45745152, -9713664, 18468864, 19611648, 8945664, 2064384, 196608],
  [-3170577, -18079020, -41917272, -36770184, 24898680, 90026424, 99451788, 74351448, 12993696, -118261824, -184429248, -103041408, 5413632, 69207552, 107062272, 91490304, 19427328, -36937728, -39223296, -17891328, -4128768, -393216],
  [2227868, 12292320, 28069528, 24284976, -16740720, -60211536, -66545032, -49536912, -8424384, 78994816, 122983552, 68694272, -3609088, -46138368, -71374848, -60993536, -12951552, 24625152, 26148864, 11927552, 2752512, 262144],
  [-136980, -287568, -149616, 274176, 169920, 232704, 292608, -36864, -285696, -184320, -36864],
  [],
  []]

end Proof3
open Proof3

theorem power3 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p3 = (triangleAngularExactRow a p1)^3 := by
  have he := AngularPackedRow.product true a ha p3 p1 p1 carry 1 2 7 (2 ^ 40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hp (x : K[X]) : (x^1)^2*x = x^3 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2 * triangleAngularExactRow a p1) (power1 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor5
