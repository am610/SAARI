import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power2

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p4 : List (List ℤ) := [
  [378, 378, -3861, -7614, 2484, 17604, 5562, -11556, -8343, 1026, 2457, 594],
  [],
  [-9396, -38880, -48600, 5184, 58968, 34992, 34344, 28512, -18792, -43416, -24300, -4536],
  [],
  [15714, 63828, 82458, 2916, -83916, -67716, -83430, -57996, 40824, 83268, 44550, 8100],
  [],
  [-6912, -27000, -34236, -648, 34236, 27000, 35532, 25704, -16848, -35424, -19008, -3456],
  [],
  [81]]

namespace Proof4
def carry : List (List ℤ) := [
  [-84303, -181728, -103392, 176976, 125532, 147330, 169461, -29250, -175725, -112500, -22500],
  [],
  [214092, 457344, 249840, -440496, -293580, -370512, -445536, 66240, 448128, 288000, 57600],
  [],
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
  have he := AngularPackedRow.product true a ha p4 p2 [[1]] carry 1 2 9 (2 ^ 31)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^2)^2 = x^4 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power2 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
