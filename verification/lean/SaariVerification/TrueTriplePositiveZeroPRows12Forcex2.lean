import SaariVerification.TrueTriplePositiveZeroPRows12ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce12x2_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior12) (ofRows prior12).x (ofRows prior12).y 11 2 =
      innerForce12x 2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
