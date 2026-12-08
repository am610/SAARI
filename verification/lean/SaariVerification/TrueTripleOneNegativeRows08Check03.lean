import SaariVerification.TrueTripleOneNegativeRows08Check02

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position8y0 : position8.y.1 = row8.y.1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.OneNegative
