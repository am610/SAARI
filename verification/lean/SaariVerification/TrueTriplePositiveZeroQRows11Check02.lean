import SaariVerification.TrueTriplePositiveZeroQRows11Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem position11x2 : position11.x.2.2 = row11.x.2.2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
