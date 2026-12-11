import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1Parts

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.Edge1

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem term0_checked : (-scalars.half * coefficients.e 1 0) * (square0 * (coefficients.e 1 1 * coefficients.e 1 1)) = term0 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.Edge1
