import SaariVerification.TrueTriplePositiveZeroPRows10ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce10x1_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior10) (ofRows prior10).x (ofRows prior10).y 9 1 =
      innerForce10x 1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
