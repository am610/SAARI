import SaariVerification.FiniteTriangleGoldenQuadraticInputData

namespace SaariVerification.FiniteTriangleGoldenQuadraticInput

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

def factor0Pow2 : List (List ℤ) := [
  [],
  [],
  [1]]


def carryfactor0Pow2 : List (List ℤ) := [
  [],
  [],
  []]


private theorem check_factor0Pow2 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor0Pow2) = value a q (.mul (.rows factor0) (.rows factor0)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor0Pow2) (.mul (.rows factor0) (.rows factor0)) (.rows carryfactor0Pow2) 64 (2^768)
  all_goals decide +kernel

def product0 : List (List ℤ) := [
  [],
  [],
  [1]]


def carryproduct0 : List (List ℤ) := [
  [],
  [],
  []]


private theorem check_product0 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows product0) = value a q (.mul (.rows [[1]]) (.rows factor0Pow2)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows product0) (.mul (.rows [[1]]) (.rows factor0Pow2)) (.rows carryproduct0) 64 (2^768)
  all_goals decide +kernel

def factor1Pow2 : List (List ℤ) := [
  [1],
  [-2],
  [1]]


def carryfactor1Pow2 : List (List ℤ) := [
  [],
  [],
  []]


private theorem check_factor1Pow2 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor1Pow2) = value a q (.mul (.rows factor1) (.rows factor1)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor1Pow2) (.mul (.rows factor1) (.rows factor1)) (.rows carryfactor1Pow2) 64 (2^768)
  all_goals decide +kernel

def product1 : List (List ℤ) := [
  [],
  [],
  [1],
  [-2],
  [1]]


def carryproduct1 : List (List ℤ) := [
  [],
  [],
  [],
  [],
  []]


private theorem check_product1 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows product1) = value a q (.mul (.rows product0) (.rows factor1Pow2)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows product1) (.mul (.rows product0) (.rows factor1Pow2)) (.rows carryproduct1) 64 (2^768)
  all_goals decide +kernel

def factor3Pow2 : List (List ℤ) := [
  [2, -1],
  [],
  [2, -2],
  [],
  [1]]


def carryfactor3Pow2 : List (List ℤ) := [
  [-1],
  [],
  [],
  [],
  []]


private theorem check_factor3Pow2 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor3Pow2) = value a q (.mul (.rows factor3) (.rows factor3)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor3Pow2) (.mul (.rows factor3) (.rows factor3)) (.rows carryfactor3Pow2) 64 (2^768)
  all_goals decide +kernel

def factor3Pow4 : List (List ℤ) := [
  [5, -3],
  [],
  [12, -8],
  [],
  [12, -6],
  [],
  [4, -4],
  [],
  [1]]


def carryfactor3Pow4 : List (List ℤ) := [
  [-1],
  [],
  [-4],
  [],
  [-4],
  [],
  [],
  [],
  []]


private theorem check_factor3Pow4 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor3Pow4) = value a q (.mul (.rows factor3Pow2) (.rows factor3Pow2)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor3Pow4) (.mul (.rows factor3Pow2) (.rows factor3Pow2)) (.rows carryfactor3Pow4) 64 (2^768)
  all_goals decide +kernel

private def factor3Pow8Block0 : List (List ℤ) := [
  [34, -21],
  [],
  [168, -104],
  [],
  [364, -224],
  [],
  [448, -280],
  [],
  [350, -210],
  [],
  [168, -112],
  []]

private def factor3Pow8Block1 : List (List ℤ) := [
  [56, -28],
  [],
  [8, -8],
  [],
  [1]]

def factor3Pow8 : List (List ℤ) := factor3Pow8Block0 ++ factor3Pow8Block1


private def carryfactor3Pow8Block0 : List (List ℤ) := [
  [-9],
  [],
  [-48],
  [],
  [-100],
  [],
  [-120],
  [],
  [-100],
  [],
  [-48],
  []]

private def carryfactor3Pow8Block1 : List (List ℤ) := [
  [-16],
  [],
  [],
  [],
  []]

def carryfactor3Pow8 : List (List ℤ) := carryfactor3Pow8Block0 ++ carryfactor3Pow8Block1


private theorem check_factor3Pow8 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor3Pow8) = value a q (.mul (.rows factor3Pow4) (.rows factor3Pow4)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor3Pow8) (.mul (.rows factor3Pow4) (.rows factor3Pow4)) (.rows carryfactor3Pow8) 64 (2^768)
  all_goals decide +kernel

private def product3Block0 : List (List ℤ) := [
  [],
  [],
  [34, -21],
  [-68, 42],
  [202, -125],
  [-336, 208],
  [532, -328],
  [-728, 448],
  [812, -504],
  [-896, 560],
  [798, -490],
  [-700, 420]]

private def product3Block1 : List (List ℤ) := [
  [518, -322],
  [-336, 224],
  [224, -140],
  [-112, 56],
  [64, -36],
  [-16, 16],
  [9, -8],
  [-2],
  [1]]

def product3 : List (List ℤ) := product3Block0 ++ product3Block1


private def carryproduct3Block0 : List (List ℤ) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

private def carryproduct3Block1 : List (List ℤ) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

def carryproduct3 : List (List ℤ) := carryproduct3Block0 ++ carryproduct3Block1


private theorem check_product3 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows product3) = value a q (.mul (.rows product1) (.rows factor3Pow8)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows product3) (.mul (.rows product1) (.rows factor3Pow8)) (.rows carryproduct3) 64 (2^768)
  all_goals decide +kernel

def factor4Pow2 : List (List ℤ) := [
  [2, -1],
  [4, -4],
  [2, 2],
  [-4],
  [1]]


def carryfactor4Pow2 : List (List ℤ) := [
  [-1],
  [],
  [],
  [],
  []]


private theorem check_factor4Pow2 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor4Pow2) = value a q (.mul (.rows factor4) (.rows factor4)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor4Pow2) (.mul (.rows factor4) (.rows factor4)) (.rows carryfactor4Pow2) 64 (2^768)
  all_goals decide +kernel

def factor4Pow4 : List (List ℤ) := [
  [5, -3],
  [24, -16],
  [36, -16],
  [-16, -8],
  [-20, 42],
  [-8, -24],
  [20, 4],
  [-8],
  [1]]


def carryfactor4Pow4 : List (List ℤ) := [
  [-1],
  [-8],
  [-12],
  [16],
  [-4],
  [],
  [],
  [],
  []]


private theorem check_factor4Pow4 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor4Pow4) = value a q (.mul (.rows factor4Pow2) (.rows factor4Pow2)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor4Pow4) (.mul (.rows factor4Pow2) (.rows factor4Pow2)) (.rows carryfactor4Pow4) 64 (2^768)
  all_goals decide +kernel

private def factor4Pow8Block0 : List (List ℤ) := [
  [34, -21],
  [336, -208],
  [1288, -792],
  [2128, -1344],
  [588, -224],
  [-3136, 1456],
  [-1904, 2408],
  [912, -2928],
  [3742, 1134],
  [-2928, -2016],
  [504, 2912],
  [-224, -1904]]

private def factor4Pow8Block1 : List (List ℤ) := [
  [504, 644],
  [-336, -112],
  [104, 8],
  [-16],
  [1]]

def factor4Pow8 : List (List ℤ) := factor4Pow8Block0 ++ factor4Pow8Block1


private def carryfactor4Pow8Block0 : List (List ℤ) := [
  [-9],
  [-96],
  [-352],
  [-560],
  [-260],
  [944],
  [536],
  [32],
  [-2020],
  [2080],
  [-912],
  [192]]

private def carryfactor4Pow8Block1 : List (List ℤ) := [
  [-16],
  [],
  [],
  [],
  []]

def carryfactor4Pow8 : List (List ℤ) := carryfactor4Pow8Block0 ++ carryfactor4Pow8Block1


private theorem check_factor4Pow8 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor4Pow8) = value a q (.mul (.rows factor4Pow4) (.rows factor4Pow4)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor4Pow8) (.mul (.rows factor4Pow4) (.rows factor4Pow4)) (.rows carryfactor4Pow8) 64 (2^768)
  all_goals decide +kernel

private def product4Block0 : List (List ℤ) := [
  [],
  [],
  [1597, -987],
  [12598, -7786],
  [38333, -23691],
  [57808, -35728],
  [51536, -31848],
  [26576, -16432],
  [-43296, 26760],
  [-120640, 74608],
  [-110740, 68288],
  [-102376, 63408]]

private def product4Block1 : List (List ℤ) := [
  [-49620, 31056],
  [84784, -53728],
  [47992, -28552],
  [73584, -43360],
  [94696, -64680],
  [-62832, 42672],
  [46508, -21294],
  [-26376, 252],
  [-62468, 45346],
  [89152, -39984],
  [-87304, 30016],
  [46624, -21744]]

private def product4Block2 : List (List ℤ) := [
  [12792, 8400],
  [-47408, 8672],
  [55196, -28228],
  [-46168, 36792],
  [32460, -29988],
  [-21072, 16912],
  [12304, -6600],
  [-6032, 1680],
  [2368, -248],
  [-704, 16],
  [145],
  [-18]]

private def product4Block3 : List (List ℤ) := [
  [1]]

def product4 : List (List ℤ) := product4Block0 ++ product4Block1 ++ product4Block2 ++ product4Block3


private def carryproduct4Block0 : List (List ℤ) := [
  [],
  [],
  [-441],
  [-3486],
  [-10521],
  [-16592],
  [-10880],
  [-22096],
  [63792],
  [-113120],
  [380604],
  [-705864]]

private def carryproduct4Block1 : List (List ℤ) := [
  [1366396],
  [-2218256],
  [3202136],
  [-4342352],
  [5248264],
  [-5806512],
  [5938332],
  [-5684568],
  [5000924],
  [-3979360],
  [2955568],
  [-2073248]]

private def carryproduct4Block2 : List (List ℤ) := [
  [1312336],
  [-727456],
  [370608],
  [-184800],
  [84336],
  [-30016],
  [7232],
  [-1024],
  [64],
  [],
  [],
  []]

private def carryproduct4Block3 : List (List ℤ) := [
  []]

def carryproduct4 : List (List ℤ) := carryproduct4Block0 ++ carryproduct4Block1 ++ carryproduct4Block2 ++ carryproduct4Block3


private theorem check_product4 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows product4) = value a q (.mul (.rows product3) (.rows factor4Pow8)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows product4) (.mul (.rows product3) (.rows factor4Pow8)) (.rows carryproduct4) 64 (2^768)
  all_goals decide +kernel

def factor5Pow2 : List (List ℤ) := [
  [2, -1],
  [-8, 4],
  [6, -2],
  [4, -4],
  [1]]


def carryfactor5Pow2 : List (List ℤ) := [
  [-1],
  [4],
  [-4],
  [],
  []]


private theorem check_factor5Pow2 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor5Pow2) = value a q (.mul (.rows factor5) (.rows factor5)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor5Pow2) (.mul (.rows factor5) (.rows factor5)) (.rows carryfactor5Pow2) 64 (2^768)
  all_goals decide +kernel

def factor5Pow4 : List (List ℤ) := [
  [5, -3],
  [-40, 24],
  [108, -64],
  [-88, 48],
  [-52, 42],
  [48, -40],
  [44, -20],
  [8, -8],
  [1]]


def carryfactor5Pow4 : List (List ℤ) := [
  [-1],
  [8],
  [-20],
  [8],
  [28],
  [-16],
  [-16],
  [],
  []]


private theorem check_factor5Pow4 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor5Pow4) = value a q (.mul (.rows factor5Pow2) (.rows factor5Pow2)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor5Pow4) (.mul (.rows factor5Pow2) (.rows factor5Pow2)) (.rows carryfactor5Pow4) 64 (2^768)
  all_goals decide +kernel

private def factor5Pow8Block0 : List (List ℤ) := [
  [34, -21],
  [-544, 336],
  [3640, -2248],
  [-12880, 7952],
  [24332, -15008],
  [-18256, 11200],
  [-11760, 7448],
  [24320, -15344],
  [3230, -1554],
  [-15344, 8976],
  [-4312, 3136],
  [4144, -2912]]

private def factor5Pow8Block1 : List (List ℤ) := [
  [3640, -2044],
  [1120, -784],
  [216, -104],
  [16, -16],
  [1]]

def factor5Pow8 : List (List ℤ) := factor5Pow8Block0 ++ factor5Pow8Block1


private def carryfactor5Pow8Block0 : List (List ℤ) := [
  [-9],
  [144],
  [-960],
  [3360],
  [-6148],
  [3888],
  [4872],
  [-8240],
  [-100],
  [4256],
  [848],
  [-928]]

private def carryfactor5Pow8Block1 : List (List ℤ) := [
  [-1040],
  [-320],
  [-64],
  [],
  []]

def carryfactor5Pow8 : List (List ℤ) := carryfactor5Pow8Block0 ++ carryfactor5Pow8Block1


private theorem check_factor5Pow8 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows factor5Pow8) = value a q (.mul (.rows factor5Pow4) (.rows factor5Pow4)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows factor5Pow8) (.mul (.rows factor5Pow4) (.rows factor5Pow4)) (.rows carryfactor5Pow8) 64 (2^768)
  all_goals decide +kernel

private def product5Block0 : List (List ℤ) := [
  [],
  [],
  [75025, -46368],
  [-608562, 376112],
  [363281, -224520],
  [8844096, -5465952],
  [-18747052, 11586316],
  [-45692472, 28239496],
  [153445628, -94834588],
  [68997248, -42642752],
  [-523473332, 323524662],
  [206970808, -127915836]]

private def product5Block1 : List (List ℤ) := [
  [539169948, -333224114],
  [-790125216, 488324448],
  [1287375820, -795649368],
  [103468648, -63923968],
  [-3199133932, 1977134648],
  [2389689536, -1476889856],
  [-1111040589, 686748227],
  [-1317267638, 813832170],
  [6684583203, -4130887317],
  [-4289553216, 2650946816],
  [1253570496, -775495560],
  [2025786272, -1250142864]]

private def product5Block2 : List (List ℤ) := [
  [-7831679168, 4838234536],
  [5596036992, -3458536704],
  [-3233802068, 2002338576],
  [-52029656, 25712064],
  [4197176956, -2589307056],
  [-3984693888, 2464741440],
  [3583567592, -2224385224],
  [-2125900464, 1325557712],
  [553877336, -347802680],
  [-50511232, 26170752],
  [-230662930, 154864581],
  [185729940, -126222954]]

private def product5Block3 : List (List ℤ) := [
  [-45273882, 32046717],
  [10442208, -2558880],
  [8896636, -13065192],
  [-8024376, 11253376],
  [-502540, -2369912],
  [430144, -659136],
  [362570, 1485826],
  [-430628, -1363748],
  [512466, 707274],
  [-281760, -309504],
  [74064, 132348],
  [-16880, -41000]]

private def product5Block4 : List (List ℤ) := [
  [5648, 8004],
  [-1152, -1216],
  [73, 184],
  [-2, -16],
  [1]]

def product5 : List (List ℤ) := product5Block0 ++ product5Block1 ++ product5Block2 ++ product5Block3 ++ product5Block4


private def carryproduct5Block0 : List (List ℤ) := [
  [],
  [],
  [-20727],
  [168126],
  [-100191],
  [-2444416],
  [5179808],
  [12632256],
  [-42402288],
  [-19129456],
  [144816706],
  [-57256484]]

private def carryproduct5Block1 : List (List ℤ) := [
  [-149611798],
  [220338448],
  [-358330444],
  [-30629480],
  [898648604],
  [-684322784],
  [308457858],
  [430033788],
  [-1963012582],
  [1212516528],
  [-141348416],
  [-889855056]]

private def carryproduct5Block2 : List (List ℤ) := [
  [2227254160],
  [-1104846720],
  [316934240],
  [47287376],
  [-523666448],
  [475779728],
  [-1036199952],
  [1152811296],
  [-579698576],
  [-13949712],
  [308855784],
  [-201485232]]

private def carryproduct5Block3 : List (List ℤ) := [
  [25523064],
  [9638624],
  [16194496],
  [-28324864],
  [19478272],
  [-7804512],
  [2764800],
  [-1233792],
  [440992],
  [-92608],
  [13632],
  [-2304]]

private def carryproduct5Block4 : List (List ℤ) := [
  [256],
  [],
  [],
  [],
  []]

def carryproduct5 : List (List ℤ) := carryproduct5Block0 ++ carryproduct5Block1 ++ carryproduct5Block2 ++ carryproduct5Block3 ++ carryproduct5Block4


private theorem check_product5 {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows product5) = value a q (.mul (.rows product4) (.rows factor5Pow8)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows product5) (.mul (.rows product4) (.rows factor5Pow8)) (.rows carryproduct5) 64 (2^768)
  all_goals decide +kernel

private def carryboundaryRowsBlock0 : List (List ℤ) := [
  [],
  [],
  [-139104],
  [1128336],
  [-766296],
  [-15831104],
  [35814356],
  [72888504],
  [-283194940],
  [-25104000],
  [893862794],
  [-848371364]]

private def carryboundaryRowsBlock1 : List (List ℤ) := [
  [-523194026],
  [2503240320],
  [-3565059676],
  [-548019464],
  [6293403000],
  [-7741114976],
  [5758818105],
  [7396255390],
  [-16926724921],
  [12327497696],
  [-7332932634],
  [-14972084228]]

private def carryboundaryRowsBlock2 : List (List ℤ) := [
  [23567499752],
  [-15977878080],
  [10682913344],
  [12513000928],
  [-17597390832],
  [15455002752],
  [-11748921528],
  [-1451072208],
  [4366787272],
  [-6167913216],
  [5071219231],
  [-1717538078]]

private def carryboundaryRowsBlock3 : List (List ℤ) := [
  [510552321],
  [359335776],
  [-479993958],
  [156829236],
  [-43475640],
  [-31731424],
  [44731158],
  [-14889164],
  [2456930],
  [2287296],
  [-3643400],
  [2087088]]

private def carryboundaryRowsBlock4 : List (List ℤ) := [
  [-949308],
  [443744],
  [-147440],
  [29536],
  [-4496],
  [704],
  [-64],
  [],
  []]

def carryboundaryRows : List (List ℤ) := carryboundaryRowsBlock0 ++ carryboundaryRowsBlock1 ++ carryboundaryRowsBlock2 ++ carryboundaryRowsBlock3 ++ carryboundaryRowsBlock4


private theorem check_boundaryRows {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows boundaryRows) = value a q (.mul (.rows product5) (.rows factor6)) := by
  apply packed_value_eq a q [-1, -1, 1] ha (.rows boundaryRows) (.mul (.rows product5) (.rows factor6)) (.rows carryboundaryRows) 64 (2^768)
  all_goals decide +kernel

theorem boundary_identity {K : Type*} [Field K] [CharZero K] (a q : K) (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    value a q (.rows boundaryRows) = value a q boundaryExpression := by
  have hfactor0Pow2 := check_factor0Pow2 a q ha
  have hproduct0 := check_product0 a q ha
  have hfactor1Pow2 := check_factor1Pow2 a q ha
  have hproduct1 := check_product1 a q ha
  have hfactor3Pow2 := check_factor3Pow2 a q ha
  have hfactor3Pow4 := check_factor3Pow4 a q ha
  have hfactor3Pow8 := check_factor3Pow8 a q ha
  have hproduct3 := check_product3 a q ha
  have hfactor4Pow2 := check_factor4Pow2 a q ha
  have hfactor4Pow4 := check_factor4Pow4 a q ha
  have hfactor4Pow8 := check_factor4Pow8 a q ha
  have hproduct4 := check_product4 a q ha
  have hfactor5Pow2 := check_factor5Pow2 a q ha
  have hfactor5Pow4 := check_factor5Pow4 a q ha
  have hfactor5Pow8 := check_factor5Pow8 a q ha
  have hproduct5 := check_product5 a q ha
  have hboundaryRows := check_boundaryRows a q ha
  simp only [value_mul] at hfactor0Pow2 hproduct0 hfactor1Pow2 hproduct1 hfactor3Pow2 hfactor3Pow4 hfactor3Pow8 hproduct3 hfactor4Pow2 hfactor4Pow4 hfactor4Pow8 hproduct4 hfactor5Pow2 hfactor5Pow4 hfactor5Pow8 hproduct5 hboundaryRows
  simp only [boundaryExpression, value_mul, value_pow]
  rw [hboundaryRows, hproduct5, hfactor5Pow8, hfactor5Pow4, hfactor5Pow2, hproduct4, hfactor4Pow8, hfactor4Pow4, hfactor4Pow2, hproduct3, hfactor3Pow8, hfactor3Pow4, hfactor3Pow2, hproduct1, hfactor1Pow2, hproduct0, hfactor0Pow2]
  ring

end SaariVerification.FiniteTriangleGoldenQuadraticInput
