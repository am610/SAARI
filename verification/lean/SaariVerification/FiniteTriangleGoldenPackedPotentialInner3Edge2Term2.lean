import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2Parts

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.InnerEdge2

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem term2_checked : (-scalars.half * coefficients.r 2 0) * (square1 * (coefficients.r 2 0 * coefficients.r 2 2 + coefficients.r 2 1 * coefficients.r 2 1 + coefficients.r 2 2 * coefficients.r 2 0)) = term2 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.InnerEdge2
