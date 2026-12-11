import SaariVerification.FiniteTriangleGoldenPotentialPrefixData

namespace SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix

open TriangleJetCoefficients

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem row0_checked : (ofReplayTable table).rowAt 0 = (ofSeed recordedSeed).rowAt 0 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix
