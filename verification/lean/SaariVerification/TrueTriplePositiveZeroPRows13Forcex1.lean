import SaariVerification.TrueTriplePositiveZeroPRows13ForceData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce13x1_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior13) (ofRows prior13).x (ofRows prior13).y 12 1 =
      innerForce13x 1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
