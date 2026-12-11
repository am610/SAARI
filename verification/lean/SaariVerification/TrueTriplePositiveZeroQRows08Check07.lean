import SaariVerification.TrueTriplePositiveZeroQRows08Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem completed8innerCube1 : completed8.innerCube.2.1 = row8.innerCube.2.1 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
