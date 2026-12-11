import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power3

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

private def p6Block0 : List (List ℤ) := [
  [111537, 822312, 2205954, 2163672, -1309284, -4847850, -3323511, 841266, 2464020, 1466748, 384912, 37908],
  [],
  [119556, 469476, 173502, -1915812, -3384018, -119556, 4594158, 3537108, -686718, -2119932, -1042470, -172044],
  [],
  [51030, 51030, -521235, -1027890, 335340, 2376540, 750870, -1560060, -1126305, 138510, 331695, 80190],
  [],
  [-422820, -1749600, -2187000, 233280, 2653560, 1574640, 1545480, 1283040, -845640, -1953720, -1093500, -204120],
  [],
  [353565, 1436130, 1855305, 65610, -1888110, -1523610, -1877175, -1304910, 918540, 1873530, 1002375, 182250],
  [],
  [-93312, -364500, -462186, -8748, 462186, 364500, 479682, 347004, -227448, -478224, -256608, -46656],
  []]

private def p6Block1 : List (List ℤ) := [
  [729]]

def p6 : List (List ℤ) := p6Block0 ++ p6Block1

namespace Proof6
private def carryBlock0 : List (List ℤ) := [
  [-501552, -1242216, -660474, 1723356, 943326, 368874, 747225, -30618, -936765, -673596, -142884],
  [],
  [4220910, 8774244, 4325886, -10424700, -6075486, -4505220, -6518718, 731916, 7320618, 4957200, 1020600],
  [],
  [-9514179, -20353680, -11007900, 20919384, 13776642, 14733090, 18018693, -2742498, -18899325, -12285108, -2475684],
  [],
  [8670726, 18522432, 10118520, -17840088, -11889990, -15005736, -18044208, 2682720, 18149184, 11664000, 2332800],
  [],
  [-2773845, -5823252, -3029724, 5552064, 3440880, 4712256, 5925312, -746496, -5785344, -3732480, -746496],
  [],
  [],
  []]

private def carryBlock1 : List (List ℤ) := [
  []]

def carry : List (List ℤ) := carryBlock0 ++ carryBlock1

end Proof6
open Proof6

theorem power6 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p6 = (triangleAngularExactRow a p1)^6 := by
  have he := AngularPackedRow.product true a ha p6 p3 [[1]] carry 1 2 13 (2 ^ 37)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^3)^2 = x^6 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power3 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
