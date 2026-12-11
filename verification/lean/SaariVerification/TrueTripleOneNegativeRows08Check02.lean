import SaariVerification.TrueTripleOneNegativeRows08Check01

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position8x2 : position8.x.2.2 = row8.x.2.2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
