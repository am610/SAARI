import SaariVerification.TrueTriplePositiveZeroPRows10Forces

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position10y2 : position10.y.2.2 = row10.y.2.2 := by
  have h := stepPositionsWith_xy_of_innerEdges (initial.scalars rational) (initial.resonance rational)
    (ofRows prior10) 9 (by decide) innerForce10x innerForce10y
    innerForce10x_checked innerForce10y_checked (2 : Fin 3)
  change (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior10) 9).y 2 10 = _
  refine (congrArg Prod.snd h).trans ?_
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
