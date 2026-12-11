import SaariVerification.TrueTriplePositiveZeroPRows10Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed10outerCube2 : completed10.outerCube.2.2 = row10.outerCube.2.2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
