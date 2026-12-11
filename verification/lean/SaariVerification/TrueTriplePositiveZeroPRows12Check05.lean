import SaariVerification.TrueTriplePositiveZeroPRows12Forces

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position12y2 : position12.y.2.2 = row12.y.2.2 := by
  have h := stepPositionsWith_xy_of_innerEdges (initial.scalars rational) (initial.resonance rational)
    (ofRows prior12) 11 (by decide) innerForce12x innerForce12y
    innerForce12x_checked innerForce12y_checked (2 : Fin 3)
  change (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior12) 11).y 2 12 = _
  refine (congrArg Prod.snd h).trans ?_
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
