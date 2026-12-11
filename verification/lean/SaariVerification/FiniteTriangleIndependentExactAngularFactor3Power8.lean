import SaariVerification.FiniteTriangleIndependentExactAngularFactor3Power4

namespace SaariVerification.FiniteTriangleIndependentExactAngular.Factor3

open Polynomial

set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

private def p8Block0 : List (List ℤ) := [
  [-24660612, -176442786, -481960125, -524945610, 176309379, 1039056822, 895604931, -31540914, -558236124, -411470928, -131989824, -16542468],
  [],
  [-31930200, -161523072, -177444432, 393450048, 1046330784, 348590304, -1151866656, -1118764224, 52173072, 557352576, 297781920, 51088320],
  [],
  [28107324, 207222624, 555900408, 545245344, -329939568, -1221658200, -837524772, 211999032, 620933040, 369620496, 96997824, 9552816],
  [],
  [10042704, 39435984, 14574168, -160928208, -284257512, -10042704, 385909272, 297117072, -57684312, -178074288, -87567480, -14451696],
  [],
  [2143260, 2143260, -21891870, -43171380, 14084280, 99814680, 31536540, -65522520, -47304810, 5817420, 13931190, 3367980],
  [],
  [-10655064, -44089920, -55112400, 5878656, 66869712, 39680928, 38946096, 32332608, -21310128, -49233744, -27556200, -5143824],
  []]

private def p8Block1 : List (List ℤ) := [
  [5939892, 24126984, 31169124, 1102248, -31720248, -25596648, -31536540, -21922488, 15431472, 31475304, 16839900, 3061800],
  [],
  [-1119744, -4374000, -5546232, -104976, 5546232, 4374000, 5756184, 4164048, -2729376, -5738688, -3079296, -559872],
  [],
  [6561]]

def p8 : List (List ℤ) := p8Block0 ++ p8Block1

namespace Proof8
private def carryBlock0 : List (List ℤ) := [
  [-24803496, -27907578, 10706823, 30322026, -782217, -18273114, -3730293, 5967594, 2142531, -801900, -352836],
  [],
  [-24826824, 23934528, -4723920, -51578208, 84558168, 83980800, -53782704, -72503424, -2711880, 18825696, 5388768],
  [],
  [-72057276, -151200432, -14346720, 303415632, -71051256, -91819008, 227762928, 129260448, -134308044, -131989824, -30198096],
  [],
  [310565664, 623055888, 272021976, -777930480, -347569704, -260363808, -520482672, -4782240, 526711248, 371848320, 77588928],
  [],
  [-374738076, -800337024, -427882176, 832109760, 539261712, 563983560, 700181172, -103208904, -736362900, -480335184, -96962832],
  [],
  [208097424, 444538368, 242844480, -428162112, -285359760, -360137664, -433060992, 64385280, 435580416, 279936000, 55987200],
  []]

private def carryBlock1 : List (List ℤ) := [
  [-44381520, -93172032, -48475584, 88833024, 55054080, 75396096, 94804992, -11943936, -92565504, -59719680, -11943936],
  [],
  [],
  [],
  []]

def carry : List (List ℤ) := carryBlock0 ++ carryBlock1

end Proof8
open Proof8

theorem power8 {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    triangleAngularExactRow a p8 = (triangleAngularExactRow a p1)^8 := by
  have he := AngularPackedRow.product true a ha p8 p4 [[1]] carry 1 2 17 (2 ^ 42)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Int.cast_one, map_one, one_mul] at he
  have hone : triangleAngularExactRow a [[1]] = 1 := by
    simp [triangleAngularExactRow, polynomialOfCoefficients]
  rw [hone, mul_one] at he
  have hp (x : K[X]) : (x^4)^2 = x^8 := by ring
  exact he.trans ((congrArg (fun y : K[X] => y^2) (power4 a ha)).trans (hp _))

end SaariVerification.FiniteTriangleIndependentExactAngular.Factor3
