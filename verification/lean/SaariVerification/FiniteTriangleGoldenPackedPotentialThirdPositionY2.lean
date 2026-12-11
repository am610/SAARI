import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdForces
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositions

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem position3_y2 : (checkedStep 2).y 2 3 = positions3.y 2 3 := by
  rw [checkedStep, stepWith_third_y]
  simp only [thirdForce_checked]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
