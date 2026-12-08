import SaariVerification.TrueTriplePositiveZeroPRows14Forces

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position14y1 : position14.y.2.1 = row14.y.2.1 := by
  have h := stepPositionsWith_xy_of_innerEdges (initial.scalars rational) (initial.resonance rational)
    (ofRows prior14) 13 (by decide) innerForce14x innerForce14y
    innerForce14x_checked innerForce14y_checked (1 : Fin 3)
  change (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior14) 13).y 1 14 = _
  refine (congrArg Prod.snd h).trans ?_
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
