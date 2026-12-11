import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power2

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def p5 : List (List ℤ) := [
  [6642, 26082, 9639, -106434, -188001, -6642, 255231, 196506, -38151, -117774, -57915, -9558],
  [],
  [5670, 5670, -57915, -114210, 37260, 264060, 83430, -173340, -125145, 15390, 36855, 8910],
  [],
  [-70470, -291600, -364500, 38880, 442260, 262440, 257580, 213840, -140940, -325620, -182250, -34020],
  [],
  [78570, 319140, 412290, 14580, -419580, -338580, -417150, -289980, 204120, 416340, 222750, 40500],
  [],
  [-25920, -101250, -128385, -2430, 128385, 101250, 133245, 96390, -63180, -132840, -71280, -12960],
  [],
  [243]]

namespace Proof5
def carry : List (List ℤ) := [
  [5426226, 32666112, 78590538, 72508500, -44720424, -174680334, -194713191, -137815398, -16124265, 227161224, 350009550, 194769180, -18011448, -140747490, -202549545, -165427362, -31710096, 69558048, 72273600, 32803200, 7560000, 720000],
  [],
  [-14551605, -84590136, -199088244, -178536744, 116015436, 434811078, 482283927, 350430570, 51111837, -567707796, -880305912, -491114808, 35540496, 342364320, 510255936, 426213504, 86130432, -175606272, -184439808, -83920896, -19353600, -1843200],
  [],
  [10372410, 56079432, 126763884, 108533952, -75889710, -271572048, -300140820, -222783912, -37178784, 355943232, 553519296, 309124224, -16240896, -207622656, -321186816, -274470912, -58281984, 110813184, 117669888, 53673984, 12386304, 1179648],
  [],
  [-821880, -1725408, -897696, 1645056, 1019520, 1396224, 1755648, -221184, -1714176, -1105920, -221184],
  [],
  [],
  [],
  []]

end Proof5
open Proof5

theorem power5 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p5 = (triangleAngularExactRow a p1)^5 := by
  have he := AngularPackedRow.product true a ha p5 p2 p1 carry 1 2 11 (2 ^ 42)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hp (x : K[X]) : (x^2)^2*x = x^5 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2 * triangleAngularExactRow a p1) (power2 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
