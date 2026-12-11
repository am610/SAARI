import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem positiveEighth_checked : inertia ![1, 1, 1] 8 = rational (6 / 7) * p * q := by
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
