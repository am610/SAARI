import SaariVerification.TrueTripleOneNegativeRows08Check04

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position8y2 : position8.y.2.2 = row8.y.2.2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
