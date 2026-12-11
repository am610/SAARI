import SaariVerification.CentralKiteFinite
import SaariVerification.CoefficientListArithmetic

namespace SaariVerification

open CoefficientList

/-- The degree-thirty-seven factor of the even/odd kite eliminant. -/
def centralKiteEliminantCoefficients : List ℤ :=
  [39858075, 0, 39858075, -139060395, 17124210, -115440795, 217615248, -42764598, 160917273,
   -172452240, 44215308, -128353329, 53738964, -19889496, 55894536, 11212992, 1386909,
   -12287376, -15790278, 2319507, 642162, 6241506, -1081984, 338994, -1364385, 241040, -88548,
   175113, -30456, 8400, -12120, 2052, -240, 336, -61, 0, 0, 1]

/-- Leading coefficient of the relation linear in the squared offset. -/
def centralKiteLinearLeadingCoefficients : List ℤ :=
  [-21257640, -472392, -59344245, 74926620, -50263821, 204965640, -119531700, 163919538,
   -342347148, 90231354, -255774627, 331112772, -25470587, 238084068, -185834001, -3030304,
   -138580863, 58600536, 4255515, 51977526, -7242225, -1536946, -12644457, -1860150, 365733,
   1892130, 1066599, -68808, -133593, -237000, 11253, -4956, 29451, -1388, 1686, -1998, 82,
   -114, 57, 0, 3]

/-- Constant coefficient of the relation linear in the squared offset. -/
def centralKiteLinearConstantCoefficients : List ℤ :=
  [14171760, 472392, 38677095, -59810076, 30351186, -161531820, 128744073, -123772050,
   317627730, -168702696, 225476091, -370646442, 126597536, -242575608, 259675392, -42718844,
   165668964, -101564040, -5719086, -73967430, 16650492, 11132432, 22664154, 2747388, -4521952,
   -5100504, -2069742, 907450, 897120, 490872, -78104, -127356, -60516, -3840, 14007, 3666,
   1458, -996, -75, -114, 30, 0, 3]

private def kiteEvenRows : List (List ℤ) :=
  [[4, 0, 12, -8, 12, -24, 8, -24, 12, -8, 12, 0, 4],
   [33, 0, 15, -70, -21, -42, 34, 30, 27, 2, -9, 0, 1],
   [-52, 0, -63, 58, 6, 84, -68, -6, -18, 0, 3],
   [-10, 0, 33, 30, 3, -18, -5, 0, 3],
   [24, 0, 3, -10, 0, 0, 1],
   [1]]

private def kiteOddRows : List (List ℤ) :=
  [[-20, 0, -36, 40, -12, 72, -16, 24, -36, -8, -12, 0, 4],
   [-4, 0, 54, 30, 24, -66, -28, -30, 12, 2, 6],
   [60, 0, 0, -82, -12, -12, 16, 6],
   [-28, 0, -18, 10, 0, 6, -2],
   [-8, 0, 0, 2]]

private def kiteEliminantEvenWitness : List (List ℤ) :=
  [[566870400, 9447840, 2620594620, -2728641168, 4605165900, -12553817400, 10501800012,
    -21708403056, 29000685312, -28299231360, 47208250944, -41372662896, 48826914256,
    -61094637816, 39227960004, -55133754768, 50129595876, -25839781176, 41451639484,
    -26153011440, 12361641432, -20793781000, 8312591784, -4471220688, 6875829872, -1288301112,
    1272104736, -1395121328, -100692288, -291625032, 108721752, 102476784, 52124856, 28422136,
    -25921068, -6351168, -11486404, 3770784, 314316, 2013952, -354384, 40536, -207776, 21984,
    -7920, 12256, -732, 480, -316, 0, -12],
   [821962080, 11337408, 2078524800, -4134689712, 1098140814, -10593298746, 7496700660,
    -6249421026, 23607826164, -4826404278, 14764424580, -30479957046, -3438724968, -20853459486,
    24110632656, 8379749914, 19360203054, -11290270044, -6447334776, -11993362920, 2577694812,
    2667125952, 5003545260, 227622132, -619865252, -1399337832, -390149592, 58230060, 248304312,
    148157112, 9447804, -21374004, -32951928, -3894916, -1268472, 4757544, 539094, 595818,
    -442752, -31218, -72288, 24126, -188, 4218, -528, 118, -108, -6, -6],
   [-708588000, -17006112, -2353693140, 2808842832, -2712724182, 9178314120, -6190156242,
    10187766252, -17219280834, 8730892476, -18344807910, 19046341944, -8792199570, 19957609080,
    -13017728754, 6765426876, -13914845676, 5591521716, -3864128656, 6410238516, -1402006584,
    1574932772, -1962193140, 95662884, -446903888, 379482252, 71839404, 84963732, -34969104,
    -32521692, -9583092, -2871084, 7409100, 297852, 1414932, -1067316, 79422, -206652, 98214,
    -11936, 15378, -5208, 650, -540, 114, -12, 6],
   [-170061120, -3779136, -474753960, 641928240, -401165784, 1758413610, -1106106840,
    1411883946, -3148708464, 960914232, -2374036092, 3333596472, -384227404, 2416221798,
    -2148897552, 26698742, -1584815040, 840472290, 40104728, 692981934, -175138872, -20806598,
    -205110708, -396750, 5999756, 40425954, 12253092, -1281930, -4853004, -4029198, 227640,
    227538, 709608, -33610, 23400, -74886, 3432, -4284, 4452, -164, 252, -114, 0, -6]]

private def kiteEliminantOddWitness : List (List ℤ) :=
  [[113374080, 1889568, 660167820, -543460752, 1577185668, -3165183864, 4867380396, -7485480864,
    11424889944, -18369092304, 18694518264, -28151986752, 36570477800, -30109082376,
    44448926796, -43791414480, 32610643236, -45280132152, 32213420276, -24328672992,
    28957610280, -13826509688, 12564880584, -10704611088, 2700038176, -4458139320, 1702467120,
    314311136, 1120796688, 265947720, -318877240, -223603920, -199195464, 78325688, 41386548,
    46278576, -7871692, -7235760, -5458548, -220624, 994536, 278760, 130072, -82656, 1320,
    -11168, 2796, -480, 324, 0, 12],
   [1077053760, 17478504, 3893395815, -5221637460, 4877585181, -18706421394, 14637988791,
    -22958217180, 44601485058, -27401228640, 52992197658, -64573988940, 35645003126,
    -75426219894, 61074190227, -32254206680, 71381318937, -38257256718, 20528633781,
    -46049521536, 14793772650, -9517586110, 20217576402, -2615925468, 3229378016, -5912517366,
    -484432188, -778477752, 1064666484, 451160706, 126218282, -78142524, -140392866, -12289394,
    -12504591, 25411140, 502001, 4170216, -2797737, -12232, -502218, 169326, 9746, 29076, -3426,
    -1444, -669, -108, 49, 0, 3],
   [-134631720, -7085880, -1096835175, 208403604, -2383840935, 3557321712, -2146547061,
    8727332850, -5495032629, 7917808806, -15553061235, 4207769046, -14595890235, 16565228154,
    -890328258, 15966242684, -10917447912, -861151080, -11102921670, 4445632866, 780266268,
    5195797274, -990388650, -299109780, -1702729704, 7194360, 58474938, 396577762, 77886204,
    -2397342, -64334292, -30157140, -1660566, 6668040, 6604653, 428058, -300893, -951786,
    -44745, -21638, 90045, 1530, 4217, -5064, 39, -252, 126, 0, 6],
   [-524355120, -11809800, -1526711895, 2069208180, -1409991705, 5898929490, -3918820176,
    5174903700, -11001555027, 4096257426, -9080567784, 12216484152, -2527060745, 9671597364,
    -8449578045, 1029180976, -6685726986, 3688338774, -303058690, 3121122360, -949536708,
    62327988, -1006213920, 79020960, -5008852, 223353270, 40124592, -2076728, -32469312,
    -18911436, 1001210, 2525472, 4237698, -225678, 30777, -587292, 30701, -29550, 51120, -2436,
    3039, -2568, 88, -144, 57, 0, 3],
   [-21257640, -472392, -59344245, 74926620, -50263821, 204965640, -119531700, 163919538,
    -342347148, 90231354, -255774627, 331112772, -25470587, 238084068, -185834001, -3030304,
    -138580863, 58600536, 4255515, 51977526, -7242225, -1536946, -12644457, -1860150, 365733,
    1892130, 1066599, -68808, -133593, -237000, 11253, -4956, 29451, -1388, 1686, -1998, 82,
    -114, 57, 0, 3]]

private def kiteLinearEvenWitness : List (List ℤ) :=
  [[-2099520, 0, -8328096, 7231680, -11542500, 28491264, 41021100, 40152348, -28789668,
    -170148276, -73703496, -11796516, 233664960, 86136312, 41174400, -159075968, -66115788,
    -29935296, 60929164, 33931764, 10891416, -13129908, -11818308, -2275272, 1159748, 2790300,
    256896, 155652, -436128, -7296, -59880, 42528, -1428, 7640, -2340, 108, -468, 60, 0, 12],
   [-4618944, 0, -11897280, 15419808, -8702316, 38860560, -51347250, 25312338, -77329944,
    90232704, -34887534, 94254702, -81574290, 27557586, -67510914, 44015546, -13040814,
    29844186, -15225952, 3596760, -8512530, 3435590, -468294, 1574454, -489180, -23124, -177750,
    37926, 19338, 9822, -518, -3138, -30, -134, 228, -12, 6, -6],
   [-839808, 0, -1819584, 2542752, -837864, 5431536, -11085552, 1972674, -9016056, 20515140,
    -1656018, 8720598, -17344796, 337644, -4965510, 8185966, 353028, 1707312, -2375854, -291924,
    -356520, 435280, 105060, 42198, -48088, -22068, -1926, 2718, 2796, -108, -46, -198, 12, 0,
    6]]

private def kiteLinearOddWitness : List (List ℤ) :=
  [[-419904, 0, -2169504, 1446336, -4408020, 7433856, 50363748, 16727148, 45586476, -171719676,
    -24230400, -167247828, 285715320, 26079072, 231095400, -276088744, -31218852, -167042424,
    149835660, 29998716, 70713648, -46531668, -17937084, -18450384, 7887876, 6522084, 2984232,
    -437372, -1476024, -270456, -89616, 204264, 8628, 18832, -15636, 276, -1308, 492, 0, 36],
   [-4304016, 0, -13419432, 14684976, -13479453, 45100800, -16469379, 43397127, -89469873,
    -15737679, -71154792, 111604251, 47890734, 71264016, -86186130, -39722466, -45836745,
    43982166, 17290199, 19687923, -15622548, -4618509, -5754387, 3916860, 801637, 1141713,
    -677430, -93799, -149262, 75450, 8808, 11874, -4635, -920, -465, 105, 81, 3, 0, -3],
   [-2729376, 0, -6228576, 8771328, -3405402, 19626624, -35858673, 8842284, -35574552, 68659353,
    -9584274, 38341062, -63454762, 4753788, -24251688, 33700908, -433182, 9440154, -11297679,
    -706554, -2334822, 2486205, 409755, 360444, -356228, -115143, -30708, 31162, 19434, 714,
    -1410, -2004, 90, 20, 117, -6, 0, -3],
   [-104976, 0, -227448, 291600, -104733, 622080, -1312794, 220401, -971487, 2236194, -151902,
    847203, -1609051, 4230, -408888, 620983, 45186, 111192, -141736, -25194, -16767, 18976,
    6834, 1083, -1267, -1050, 30, 23, 87, -6, 0, -3]]

private def kiteLinearMultiplier : List ℤ :=
  [0, 0, 0, 0, 0, 0, -64, 0, 0, 64]

private def kiteTerminalCoefficients : List ℤ :=
  [0, 0, 0, 0, 0, 0, -30611001600, 0, -112240339200, 198631388160, -156002734080, 710175237120,
   -675649050624, 950870928384, -2042443289088, 1538611117056, -2604165666048, 3470526342144,
   -2463697513728, 4180775316480, -3740256186624, 2797601642496, -4242885608448, 2499336953856,
   -2241394707456, 2671956633600, -852566117376, 1229567772672, -865958681856, -60337182720,
   -424151296000, -51057899520, 199229031936, 69509605376, 184235020800, -85260896256,
   5255261696, -86509830144, 12315820800, -4045320192, 21605773056, 2979111936, 206816256,
   -3055561728, -1820969472, 224758784, 185467392, 409574400, -67838208, 8598528, -50269440,
   8920064, -1817856, 3262464, -570880, 61440, -84480, 16384, 0, 0, -256]

private def kiteEquilateralLeadingQuotient : List ℤ :=
  [-333475569864, 192572237592, -111138741873, 64165770324, -37029492684, 21320268228,
   -12303320328, 7052116230, -3986991060, 2320628292, -1243738811, 663171840, -406089408,
   141695924, -73418469, 48242076, 21720798, -3452820, 5821761, -18476782, 4354662, -5646612,
   5666373, -1262154, 1766880, -1051428, 233427, -327540, 122340, -30180, 37029, -8408, 2526,
   -2340, 280, -114, 66, 0, 3]

private def kiteEquilateralConstantQuotient : List ℤ :=
  [1333925899056, -770288477976, 444629073987, -256742889300, 148199574267, -85527119160,
   49356943398, -28467782370, 16346438556, -9433026558, 5373654155, -3020793372, 1749018873,
   -926072588, 496447827, -294451248, 110259621, -64295736, 38659569, 3223898, 7336359,
   -2636178, -5109265, -1794522, -195771, 1101994, 624657, 64848, -90821, -142008, -4239, -4884,
   18759, -348, 1584, -1338, 42, -114, 39, 0, 3]

private def kiteLinearRows : List (List ℤ) :=
  [centralKiteLinearConstantCoefficients, centralKiteLinearLeadingCoefficients]

private theorem kiteEvenOdd (z t : ℝ) :
    centralKiteEquation z t = rowsEval z (t ^ 2) kiteEvenRows + t * rowsEval z (t ^ 2) kiteOddRows := by
  simp only [centralKiteEquation, kiteEvenRows, kiteOddRows, rowsEval, intEval, List.map, hornerCoefficients,
    Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring

private theorem kiteEvenOdd_zero {z t : ℝ} (ht : t ≠ 0)
    (h : centralKiteEquation z t = 0) (h' : centralKiteEquation z (-t) = 0) :
    rowsEval z (t ^ 2) kiteEvenRows = 0 ∧ rowsEval z (t ^ 2) kiteOddRows = 0 := by
  rw [kiteEvenOdd] at h h'
  rw [neg_sq] at h'
  refine ⟨by linarith only [h, h'], (mul_eq_zero.mp ?_).resolve_left ht⟩
  linarith only [h, h']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem kiteTerminalIdentity :
    normalizeRows (rowsAdd (rowsMul kiteEliminantEvenWitness kiteEvenRows)
      (rowsMul kiteEliminantOddWitness kiteOddRows)) = [kiteTerminalCoefficients] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem kiteLinearIdentity :
    normalizeRows (rowsAdd (rowsMul kiteLinearEvenWitness kiteEvenRows)
      (rowsMul kiteLinearOddWitness kiteOddRows)) =
      normalizeRows (rowsMul [kiteLinearMultiplier] kiteLinearRows) := by
  decide +kernel

private def terminalFactors : List (List ℤ) :=
  [[-256], [-1, 1], [-1, 1], [-1, 1], [0, 0, 0, 0, 0, 0, 1], [-3, 0, 1],
    [1, 0, 1], [1, 0, 1], [1, 0, 1], [1, 1, 1], [1, 1, 1], [1, 1, 1]]

private theorem intEval_mul_factors (z : ℝ) (factors : List (List ℤ)) (cs : List ℤ) :
    intEval z (factors.foldr intMul cs) = (factors.map (intEval z)).prod * intEval z cs := by
  induction factors with
  | nil => simp
  | cons a as ih => simp only [List.foldr_cons, intEval_mul, ih, List.map_cons, List.prod_cons, mul_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem kiteTerminalFactors :
    trim 0 (terminalFactors.foldr intMul centralKiteEliminantCoefficients) = kiteTerminalCoefficients := by
  decide +kernel

private theorem kiteTerminal_eval (z : ℝ) :
    intEval z kiteTerminalCoefficients =
      -256 * (z - 1) ^ 3 * z ^ 6 * (z ^ 2 - 3) * (z ^ 2 + 1) ^ 3 * (z ^ 2 + z + 1) ^ 3 *
        intEval z centralKiteEliminantCoefficients := by
  rw [← kiteTerminalFactors, intEval_trim, intEval_mul_factors]
  simp only [terminalFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, intEval,
    hornerCoefficients, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring

/-- The squared kite equations force either the equilateral separation
or a real root of the degree-thirty-seven factor, for separation above one. -/
theorem centralKite_eliminant_of_equations {z t : ℝ} (hz : 1 < z) (ht : t ≠ 0)
    (h : centralKiteEquation z t = 0) (h' : centralKiteEquation z (-t) = 0) :
    z ^ 2 = 3 ∨ intEval z centralKiteEliminantCoefficients = 0 := by
  obtain ⟨hEven, hOdd⟩ := kiteEvenOdd_zero ht h h'
  have he := congrArg (rowsEval z (t ^ 2)) kiteTerminalIdentity
  rw [rowsEval_normalize, rowsEval_add, rowsEval_mul, rowsEval_mul, hEven, hOdd,
    mul_zero, mul_zero, zero_add] at he
  have hEval : intEval z kiteTerminalCoefficients = 0 := by
    simpa only [rowsEval, List.map_cons, List.map_nil, hornerCoefficients, mul_zero, add_zero] using he.symm
  rw [kiteTerminal_eval] at hEval
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hA : 0 < (z ^ 2 + 1) ^ 3 := by positivity
  have hB : 0 < (z ^ 2 + z + 1) ^ 3 := by positivity
  have hC : (z - 1) ^ 3 ≠ 0 := pow_ne_zero _ (sub_pos.mpr hz).ne'
  simp only [mul_eq_zero, hA.ne', hB.ne', hC, pow_ne_zero _ hz0.ne', sub_eq_zero] at hEval
  norm_num at hEval
  exact hEval

private theorem kiteLinearMultiplier_eval (z : ℝ) :
    intEval z kiteLinearMultiplier = 64 * z ^ 6 * (z - 1) * (z ^ 2 + z + 1) := by
  simp only [kiteLinearMultiplier, intEval, List.map_cons, List.map_nil, hornerCoefficients,
    Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  ring

/-- The second Bézout identity recovers the squared axial offset. -/
theorem centralKite_linear_of_equations {z t : ℝ} (hz : 1 < z) (ht : t ≠ 0)
    (h : centralKiteEquation z t = 0) (h' : centralKiteEquation z (-t) = 0) :
    intEval z centralKiteLinearConstantCoefficients +
      t ^ 2 * intEval z centralKiteLinearLeadingCoefficients = 0 := by
  obtain ⟨hEven, hOdd⟩ := kiteEvenOdd_zero ht h h'
  have he := congrArg (rowsEval z (t ^ 2)) kiteLinearIdentity
  rw [rowsEval_normalize, rowsEval_normalize, rowsEval_add, rowsEval_mul, rowsEval_mul,
    rowsEval_mul, hEven, hOdd, mul_zero, mul_zero, zero_add] at he
  simp only [rowsEval, kiteLinearRows, List.map_cons, List.map_nil, hornerCoefficients,
    mul_zero, add_zero] at he
  rw [kiteLinearMultiplier_eval] at he
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hBase : 0 < z - 1 := sub_pos.mpr hz
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

private theorem kiteEquilateralLeadingIdentity :
    trim 0 (intAdd (intMul [-3, 0, 1] kiteEquilateralLeadingQuotient)
      [-1000447967232, 577716240384]) = centralKiteLinearLeadingCoefficients := by
  decide +kernel

private theorem kiteEquilateralConstantIdentity :
    trim 0 (intAdd (intMul [-3, 0, 1] kiteEquilateralConstantQuotient)
      [4001791868928, -2310864961536]) = centralKiteLinearConstantCoefficients := by
  decide +kernel

/-- The squared offset equals four at equilateral transverse separation. -/
theorem centralKite_equilateral_offset {z t : ℝ} (hz : 1 < z) (ht : t ≠ 0) (hz2 : z ^ 2 = 3)
    (h : centralKiteEquation z t = 0) (h' : centralKiteEquation z (-t) = 0) : t ^ 2 = 4 := by
  have he := centralKite_linear_of_equations hz ht h h'
  have hQuad : intEval z [-3, 0, 1] = 0 := by
    simp only [intEval, hornerCoefficients, List.map_cons, List.map_nil, Int.cast_ofNat, Int.cast_neg,
      Int.cast_zero, Int.cast_one]
    nlinarith only [hz2]
  rw [← kiteEquilateralLeadingIdentity, ← kiteEquilateralConstantIdentity,
    intEval_trim, intEval_trim, intEval_add, intEval_add, intEval_mul, intEval_mul,
    hQuad, zero_mul, zero_mul, zero_add, zero_add] at he
  simp only [intEval, hornerCoefficients, List.map_cons, List.map_nil, Int.cast_ofNat, Int.cast_neg,
    mul_zero, add_zero] at he
  have hFactor : (t ^ 2 - 4) * (577716240384 * z - 1000447967232) = 0 := by linear_combination he
  have hn : 577716240384 * z - 1000447967232 ≠ 0 := by
    intro hzero
    have hz' : z = 1000447967232 / 577716240384 := by linarith only [hzero]
    rw [hz'] at hz2
    norm_num at hz2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hn)

end SaariVerification
