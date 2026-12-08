import SaariVerification.TrueTriplePositiveZeroPRows14ForceData
import SaariVerification.TrueTriplePositiveZeroPRows14Square1

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerForce14x1_checked :
    positionInnerEdgeWith (initial.scalars rational) (ofRows prior14) (ofRows prior14).x (ofRows prior14).y 13 1 =
      innerForce14x 1 := by
  rw [positionInnerEdgeWith_eq_of_squares (initial.scalars rational) (ofRows prior14) (ofRows prior14).x
    (ofRows prior14).y innerSquare14_1 13 1 (innerSquare14_1_checked)]
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
