import SaariVerification.TrueTripleOneNegativeRows08Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position8q : position8.q = row8.q := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
