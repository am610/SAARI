import SaariVerification.TrueTriplePositiveZeroPRows09Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed9innerCube1 : completed9.innerCube.2.1 = row9.innerCube.2.1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
