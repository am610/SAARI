import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0Parts

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.Edge0

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem term2_checked : (-scalars.half * coefficients.e 0 0) * (square1 * (coefficients.e 0 0 * coefficients.e 0 1 + coefficients.e 0 1 * coefficients.e 0 0)) = term2 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.Edge0
