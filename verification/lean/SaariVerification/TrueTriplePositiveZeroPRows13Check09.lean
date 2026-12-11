import SaariVerification.TrueTriplePositiveZeroPRows13Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed13outerCube0 : completed13.outerCube.1 = row13.outerCube.1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
