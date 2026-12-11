import SaariVerification.TrueTriplePositiveZeroQRows10

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

noncomputable def row11 : Row Ring :=
  ⟨((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)], polyX [0, (-4 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 72 : ℚ), 0, (5 / 264 : ℚ)], polyX [(-8 / 495 : ℚ), 0, (16 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 72 : ℚ), 0, (5 / 264 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)], polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 72 : ℚ), 0, (5 / 264 : ℚ)], polyX [(4 / 495 : ℚ), 0, (-8 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 252 : ℚ), 0, (5 / 252 : ℚ)], polyX [0, (-2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 72 : ℚ), 0, (-5 / 264 : ℚ)], polyX [(-4 / 495 : ℚ), 0, (8 / 495 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 126 : ℚ), 0, (5 / 126 : ℚ)], polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 36 : ℚ), 0, (-5 / 132 : ℚ)], polyX [(4 / 495 : ℚ), 0, (-8 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [0, polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [0, polyX [(4 / 495 : ℚ), 0, (-8 / 495 : ℚ)]]]]) 0)),
   ((fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)], polyX [0, (-4 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 72 : ℚ), 0, (-5 / 264 : ℚ)], polyX [(8 / 495 : ℚ), 0, (-16 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 72 : ℚ), 0, (-5 / 264 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(1 / 252 : ℚ), 0, (-5 / 252 : ℚ)], polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (1 / 72 : ℚ), 0, (-5 / 264 : ℚ)], polyX [(-4 / 495 : ℚ), 0, (8 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 252 : ℚ), 0, (5 / 252 : ℚ)], polyX [0, (-2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 72 : ℚ), 0, (5 / 264 : ℚ)], polyX [(4 / 495 : ℚ), 0, (-8 / 495 : ℚ)]]]]) 0),
    (fromBasis 0 (polySpin [0, polyQ [polyP [polyX [(-1 / 126 : ℚ), 0, (5 / 126 : ℚ)], polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [polyX [0, (-1 / 36 : ℚ), 0, (5 / 132 : ℚ)], polyX [(-4 / 495 : ℚ), 0, (8 / 495 : ℚ)]]]]) 0 0 (polySpin [0, polyQ [polyP [0, polyX [0, (2 / 147 : ℚ)]]]]) (polySpin [0, polyQ [polyP [0, polyX [(-4 / 495 : ℚ), 0, (8 / 495 : ℚ)]]]]) 0)),
   0,
   0,
   (0,
    0,
    0),
   (0,
    0,
    0)⟩

noncomputable def prior11 : Array (Row Ring) := #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10]
noncomputable def position11 : Row Ring :=
  (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior11) 10).rowAt 11

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
