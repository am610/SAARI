import SaariVerification.FiniteTriangleGoldenPotentialPrefixData

namespace SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix

open TriangleJetCoefficients

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem outer2_checked : ((ofReplayTable table).rowAt 2).e.2.2 = ((checkedStep 1).rowAt 2).e.2.2 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.SecondPotentialPrefix
