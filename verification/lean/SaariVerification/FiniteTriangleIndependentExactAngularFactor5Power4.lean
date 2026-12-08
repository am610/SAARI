import SaariVerification.FiniteTriangleIndependentExactAngularFactor5Power2

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor5

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p4 : List (List ℤ) := [
  [378, 378, -3861, -7614, 2484, 17604, 5562, -11556, -8343, 1026, 2457, 594],
  [-3024, -3024, 30888, 60912, -19872, -140832, -44496, 92448, 66744, -8208, -19656, -4752],
  [18468, 47952, -44064, -187920, 648, 387504, 99144, -305856, -181440, 68040, 83268, 18792],
  [-68472, -245376, -168048, 274752, 274320, -353376, 28080, 540864, 154224, -293328, -224424, -46224],
  [134514, 536436, 603882, -181116, -751788, -205956, -406566, -585036, 132840, 620676, 375462, 72036],
  [-138024, -566352, -718632, 29808, 807408, 550800, 608472, 460080, -313632, -680400, -372600, -68688],
  [69768, 282312, 364068, 12312, -369900, -297864, -369252, -257688, 180144, 368496, 197208, 35856],
  [-13824, -54000, -68472, -1296, 68472, 54000, 71064, 51408, -33696, -70848, -38016, -6912],
  [81]]

namespace Proof4
def carry : List (List ℤ) := [
  [-84303, -181728, -103392, 176976, 125532, 147330, 169461, -29250, -175725, -112500, -22500],
  [674424, 1453824, 827136, -1415808, -1004256, -1178640, -1355688, 234000, 1405800, 900000, 180000],
  [-2237364, -4818816, -2731248, 4687920, 3306348, 3906432, 4512600, -768240, -4665528, -2988000, -597600],
  [3982248, 8559360, 4807584, -8306208, -5778504, -6937632, -8095968, 1333440, 8311968, 5328000, 1065600],
  [-4054932, -8683344, -4801968, 8391744, 5701392, 7036128, 8350416, -1299744, -8474832, -5440320, -1088064],
  [2260656, 4809024, 2597184, -4620672, -3028320, -3894912, -4734720, 677376, 4727808, 3041280, 608256],
  [-547920, -1150272, -598464, 1096704, 679680, 930816, 1170432, -147456, -1142784, -737280, -147456],
  [],
  []]

end Proof4
open Proof4

theorem power4 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p4 = (triangleAngularExactRow a p1)^4 := by
  have he := AngularPackedRow.product true a ha p4 p2 [[1]] carry 1 2 9 (2 ^ 36)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^2)^2 = x^4 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power2 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor5
