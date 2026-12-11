import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0Term0
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0Term1
import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixExterior0Term2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

open Edge0

theorem row2_exterior0_checked :
    exteriorReciprocalStepWith scalars coefficients coefficients 1 0 = coefficients.e 0 2 := by
  rw [exteriorReciprocalStepWith_second, square0_checked, square1_checked, square2_checked,
    term0_checked, term1_checked, term2_checked]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
