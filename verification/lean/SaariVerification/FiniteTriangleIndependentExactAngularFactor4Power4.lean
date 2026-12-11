import SaariVerification.FiniteTriangleIndependentExactAngularFactor4Power2

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor4

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p4 : List (List ℤ) := [
  [378, 378, -3861, -7614, 2484, 17604, 5562, -11556, -8343, 1026, 2457, 594],
  [-18792, -77760, -97200, 10368, 117936, 69984, 68688, 57024, -37584, -86832, -48600, -9072],
  [72252, 294192, 378432, 6480, -394632, -305856, -368064, -260496, 182088, 376488, 202500, 36936],
  [-118152, -471312, -603720, -16848, 609552, 486864, 617976, 437616, -298080, -616464, -330264, -60048],
  [99954, 387828, 493290, 10692, -494748, -391716, -509814, -366444, 243000, 508356, 272646, 49572],
  [-44064, -162000, -205416, -3888, 205416, 162000, 213192, 154224, -101088, -212544, -114048, -20736],
  [8856, 27000, 34236, 648, -34236, -27000, -35532, -25704, 16848, 35424, 19008, 3456],
  [-648],
  [81]]

namespace Proof4
def carry : List (List ℤ) := [
  [-84303, -181728, -103392, 176976, 125532, 147330, 169461, -29250, -175725, -112500, -22500],
  [428184, 914688, 499680, -880992, -587160, -741024, -891072, 132480, 896256, 576000, 115200],
  [-762012, -1607616, -848304, 1537200, 973260, 1301328, 1615968, -213696, -1590912, -1025280, -205056],
  [547920, 1150272, 598464, -1096704, -679680, -930816, -1170432, 147456, 1142784, 737280, 147456],
  [-136980, -287568, -149616, 274176, 169920, 232704, 292608, -36864, -285696, -184320, -36864],
  [],
  [],
  [],
  []]

end Proof4
open Proof4

theorem power4 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p4 = (triangleAngularExactRow a p1)^4 := by
  have he := AngularPackedRow.product true a ha p4 p2 [[1]] carry 1 2 9 (2 ^ 33)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^2)^2 = x^4 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power2 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor4
