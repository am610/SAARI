import SaariVerification.TrueTriplePositiveZeroPRows10ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce10y2_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior10) (ofRows prior10).y (ofRows prior10).x 9 2 =
      innerForce10y 2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
