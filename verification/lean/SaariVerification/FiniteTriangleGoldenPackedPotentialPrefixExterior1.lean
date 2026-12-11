import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1Term0
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1Term1
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior1Term2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

open Edge1

theorem row2_exterior1_checked :
    exteriorReciprocalStepWith scalars coefficients coefficients 1 1 = coefficients.e 1 2 := by
  rw [exteriorReciprocalStepWith_second, square0_checked, square1_checked, square2_checked,
    term0_checked, term1_checked, term2_checked]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
