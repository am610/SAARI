import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1Term0
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1Term1
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1Term2
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1Term3
import SaariVerification.FiniteTriangleGoldenPackedPotentialValues

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

open InnerEdge1

theorem inner3_1_checked : (checkedStep 2).r 1 3 = nextInner 1 := by
  rw [(third_reciprocals 1).1, innerReciprocalStepWith_third, square0_checked, square1_checked,
    square2_checked, square3_checked, term0_checked, term1_checked, term2_checked, term3_checked]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
