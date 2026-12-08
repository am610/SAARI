import SaariVerification.TrueTriplePositiveZeroPRows11Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed11outerCube1 : completed11.outerCube.2.1 = row11.outerCube.2.1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
