import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixData

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem row2_exterior2_checked :
    exteriorReciprocalStepWith scalars coefficients coefficients 1 2 = coefficients.e 2 2 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
