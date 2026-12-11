import SaariVerification.TrueTriplePositiveZeroPRows11ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce11x1_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior11) (ofRows prior11).x (ofRows prior11).y 10 1 =
      innerForce11x 1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
