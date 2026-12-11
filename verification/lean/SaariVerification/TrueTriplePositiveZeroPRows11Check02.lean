import SaariVerification.TrueTriplePositiveZeroPRows11Forces

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position11x2 : position11.x.2.2 = row11.x.2.2 := by
  have h := stepPositionsWith_xy_of_innerEdges (initial.scalars rational) (initial.resonance rational)
    (ofRows prior11) 10 (by decide) innerForce11x innerForce11y
    innerForce11x_checked innerForce11y_checked (2 : Fin 3)
  change (stepPositionsWith (initial.scalars rational) (initial.resonance rational) (ofRows prior11) 10).x 2 11 = _
  refine (congrArg Prod.fst h).trans ?_
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
