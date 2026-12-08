import SaariVerification.TrueTripleOneNegativeRows08Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position8p : position8.p = row8.p := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
