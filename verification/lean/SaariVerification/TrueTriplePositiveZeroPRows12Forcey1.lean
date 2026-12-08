import SaariVerification.TrueTriplePositiveZeroPRows12ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce12y1_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior12) (ofRows prior12).y (ofRows prior12).x 11 1 =
      innerForce12y 1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
