import SaariVerification.TrueTriplePositiveZeroQRows08

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

noncomputable def row9 : Row Ring :=
  ⟨((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 42 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(1 / 90 : ℚ), 0, (-1 / 45 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(1 / 270 : ℚ), 0, (-1 / 135 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (-1 / 42 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(-1 / 90 : ℚ), 0, (1 / 45 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(1 / 270 : ℚ), 0, (-1 / 135 : ℚ)]]]]) 0),
    (fromBasis 0 0 0 0 0 (polySpin [0, polyQ [polyP [polyX [0, (-1 / 63 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(-1 / 135 : ℚ), 0, (2 / 135 : ℚ)]]]]) 0)),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 42 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(-1 / 90 : ℚ), 0, (1 / 45 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(-1 / 270 : ℚ), 0, (1 / 135 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (-1 / 42 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(1 / 90 : ℚ), 0, (-1 / 45 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 126 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(-1 / 270 : ℚ), 0, (1 / 135 : ℚ)]]]]) 0),
    (fromBasis 0 0 0 0 0 (polySpin [0, polyQ [polyP [polyX [0, (-1 / 63 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [(1 / 135 : ℚ), 0, (-2 / 135 : ℚ)]]]]) 0)),
   (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 81 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 81 : ℚ)]]]]) 0 0 0 0 0),
   (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 81 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 81 : ℚ)]]]]) 0 0 0 0 0),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 7 : ℚ)]]]]) 0 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 7 : ℚ)]]]]) 0 0 0 0 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [0, (1 / 7 : ℚ)]]]]) 0 0 0 0 0 0)),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [0, polyX [0, (15 / 1 : ℚ)], polyX [(-27 / 14 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(-5 / 6 : ℚ), 0, (35 / 6 : ℚ)], polyX [0, (5 / 1 : ℚ)], polyX [(9 / 14 : ℚ)]]]]) 0 0),
    (fromBasis 0 0 0 0 0 (polySpin [0, polyQ [polyP [polyX [(-5 / 6 : ℚ), 0, (35 / 6 : ℚ)], polyX [0, (-10 / 1 : ℚ)], polyX [(-9 / 7 : ℚ)]]]]) 0 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [0, polyX [0, (-15 / 1 : ℚ)], polyX [(27 / 14 : ℚ)]]]]) 0 0 0 (polySpin [0, polyQ [polyP [polyX [(-5 / 6 : ℚ), 0, (35 / 6 : ℚ)], polyX [0, (5 / 1 : ℚ)], polyX [(9 / 14 : ℚ)]]]]) 0 0))⟩

noncomputable def prior9 : Array (Row Ring) := #[row0, row1, row2, row3, row4, row5, row6, row7, row8]
noncomputable def position9 : Row Ring :=
  (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior9) 8).rowAt 9

noncomputable def completed9 : Row Ring :=
  (stepCubesWith (initial.scalars rational) (ofRows prior9) (ofRows (prior9.push row9)) 8).rowAt 9

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
