import SaariVerification.TrueTriplePositiveZeroPRows11ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce11y0_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior11) (ofRows prior11).y (ofRows prior11).x 10 0 =
      innerForce11y 0 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
