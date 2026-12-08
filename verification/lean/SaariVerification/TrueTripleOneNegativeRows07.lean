import SaariVerification.TrueTripleOneNegativeRows06

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

noncomputable def row7 : Row Ring :=
  ⟨((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-2 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-2 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(4 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 63 : ℚ)]]]]) 0 0 0 0 0)),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-2 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 126 : ℚ)]]]]) 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-2 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 126 : ℚ)]]]]) 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(4 / 225 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 63 : ℚ)]]]]) 0 0 0 0 0)),
   0,
   0,
   (0,
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 25 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 25 : ℚ)]]]]) 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 25 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 25 : ℚ)]]]]) 0 0)),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (-5 / 2 : ℚ)], polyX [(-3 / 1 : ℚ)]], polyP [polyX [(-3 / 1 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [0, (-5 / 2 : ℚ)]]]]) 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (-5 / 2 : ℚ)], polyX [(3 / 2 : ℚ)]], polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [0, (5 / 2 : ℚ)], polyX [(-3 / 2 : ℚ)]], polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (-5 / 1 : ℚ)], polyX [(-3 / 2 : ℚ)]], polyP [polyX [(-3 / 2 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [0, polyX [(-3 / 2 : ℚ)]], polyP [polyX [(3 / 2 : ℚ)]]]]) 0 0))⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies7 : calculation 7 = #[row0, row1, row2, row3, row4, row5, row6, row7] := by
  rw [calculation, replay, ← calculation, verifies6]
  let rows : Array (Row Ring) := #[row0, row1, row2, row3, row4, row5, row6]
  have hPos : ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows rows) 6).rowAt 7).positions = row7.positions := by
    dsimp only [rows]
    decide +kernel
  rw [rowAt_stepWith_of_positions (r := row7) _ _ rows _ (by decide) hPos]
  dsimp only [rows]
  decide +kernel


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
