import SaariVerification.TrueTriplePositiveZeroPRows12Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed12innerCube2 : completed12.innerCube.2.2 = row12.innerCube.2.2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
