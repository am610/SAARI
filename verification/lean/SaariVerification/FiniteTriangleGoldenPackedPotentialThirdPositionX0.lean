import SaariVerification.FiniteTriangleThirdPositionReplay
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositions

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem position3_x0 :
    (checkedStep 2).x 0 3 = positions3.x 0 3 := by
  rw [checkedStep, stepWith_third_x]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
