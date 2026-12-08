import SaariVerification.TrueTripleOneNegativeRows00

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

noncomputable def row3 : Row Ring :=
  ⟨(0,
    0,
    0),
   (0,
    0,
    0),
   (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 4 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 4 : ℚ)]]]]) 0 0 0 0 0),
   (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 4 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 4 : ℚ)]]]]) 0 0 0 0 0),
   (0,
    0,
    0),
   (0,
    0,
    0)⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies3 : calculation 3 = #[row0, row1, row2, row3] := by
  rw [calculation, replay, ← calculation, verifies2]
  decide +kernel


noncomputable def row4 : Row Ring :=
  ⟨((fromBasis (polySpin [polyQ [polyP [polyX [0, (2 / 63 : ℚ)], 0, polyX [(9 / 14 : ℚ)]], polyP [0, polyX [(9 / 7 : ℚ)]]]]) 0 0 (baseRat (1 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(-3 / 14 : ℚ)]], polyP [0, polyX [(-3 / 7 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (2 / 63 : ℚ)]], polyP [0, polyX [(-9 / 7 : ℚ)]]]]) 0 0 (baseRat (1 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(3 / 7 : ℚ)]], polyP [0, polyX [(-3 / 7 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (-4 / 63 : ℚ)], 0, polyX [(-9 / 14 : ℚ)]]]]) 0 0 (baseRat (-2 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(-3 / 14 : ℚ)]], polyP [0, polyX [(6 / 7 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [polyX [0, (2 / 63 : ℚ)], 0, polyX [(9 / 14 : ℚ)]], polyP [0, polyX [(9 / 7 : ℚ)]]]]) 0 0 (baseRat (-1 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(-3 / 14 : ℚ)]], polyP [0, polyX [(-3 / 7 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (2 / 63 : ℚ)]], polyP [0, polyX [(-9 / 7 : ℚ)]]]]) 0 0 (baseRat (-1 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(3 / 7 : ℚ)]], polyP [0, polyX [(-3 / 7 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (-4 / 63 : ℚ)], 0, polyX [(-9 / 14 : ℚ)]]]]) 0 0 (baseRat (2 / 45)) (polySpin [polyQ [polyP [0, 0, polyX [(-3 / 14 : ℚ)]], polyP [0, polyX [(6 / 7 : ℚ)]]]]) 0 0 0)),
   0,
   0,
   ((fromBasis (polySpin [polyQ [polyP [0, 0, polyX [(153 / 14 : ℚ)]], polyP [0, polyX [(306 / 7 : ℚ)]], polyP [polyX [(9 / 1 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, 0, polyX [(-153 / 14 : ℚ)]], 0, polyP [polyX [(9 / 1 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (-1 / 7 : ℚ)], 0, polyX [(153 / 14 : ℚ)]], polyP [0, polyX [(-153 / 7 : ℚ)]], polyP [polyX [(9 / 1 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 7 : ℚ)], 0, polyX [(-153 / 14 : ℚ)]], polyP [0, polyX [(153 / 7 : ℚ)]], polyP [polyX [(-9 / 1 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [0, (1 / 7 : ℚ)], 0, polyX [(153 / 14 : ℚ)]], polyP [0, polyX [(-153 / 7 : ℚ)]], polyP [polyX [(-18 / 1 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [0, (-1 / 7 : ℚ)], 0, polyX [(-153 / 14 : ℚ)]], polyP [0, polyX [(-153 / 7 : ℚ)]]]]) 0 0 0)),
   ((fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 4 : ℚ), 0, (5 / 4 : ℚ)], polyX [0, (3 / 1 : ℚ)]], polyP [polyX [0, (3 / 1 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(-1 / 4 : ℚ), 0, (5 / 4 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 4 : ℚ), 0, (5 / 4 : ℚ)], polyX [0, (-3 / 2 : ℚ)]], polyP [polyX [0, (-3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [polyX [(1 / 4 : ℚ), 0, (-5 / 4 : ℚ)], polyX [0, (3 / 2 : ℚ)]], polyP [polyX [0, (-3 / 2 : ℚ)]]]]) 0 0 0),
    (fromBasis (polySpin [polyQ [polyP [polyX [(-1 / 2 : ℚ), 0, (5 / 2 : ℚ)], polyX [0, (3 / 2 : ℚ)]], polyP [polyX [0, (3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [polyQ [polyP [0, polyX [0, (3 / 2 : ℚ)]], polyP [polyX [0, (-3 / 2 : ℚ)]]]]) 0 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies4 : calculation 4 = #[row0, row1, row2, row3, row4] := by
  rw [calculation, replay, ← calculation, verifies3]
  decide +kernel


noncomputable def row5 : Row Ring :=
  ⟨(0,
    0,
    0),
   (0,
    0,
    0),
   0,
   0,
   (0,
    0,
    0),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 2 : ℚ)]]]]) 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 2 : ℚ)]]]]) 0 0),
    (fromBasis 0 0 0 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 1 : ℚ)]]]]) 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies5 : calculation 5 = #[row0, row1, row2, row3, row4, row5] := by
  rw [calculation, replay, ← calculation, verifies4]
  decide +kernel


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
