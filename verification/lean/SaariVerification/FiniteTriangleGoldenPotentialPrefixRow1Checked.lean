import SaariVerification.FiniteTriangleGoldenPotentialPrefixData

namespace SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix

open TriangleJetCoefficients

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem row1_checked : (ofReplayTable table).rowAt 1 = (checkedStep 0).rowAt 1 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix
