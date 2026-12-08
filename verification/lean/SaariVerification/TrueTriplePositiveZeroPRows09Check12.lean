import SaariVerification.TrueTriplePositiveZeroPRows09Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position9p : position9.p = row9.p := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
