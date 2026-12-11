import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1Parts

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.InnerEdge1

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem term2_checked : (-scalars.half * coefficients.r 1 0) * (square1 * (coefficients.r 1 0 * coefficients.r 1 2 + coefficients.r 1 1 * coefficients.r 1 1 + coefficients.r 1 2 * coefficients.r 1 0)) = term2 := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.InnerEdge1
