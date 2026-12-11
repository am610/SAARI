import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2Term0
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2Term1
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2Term2
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2Term3
import SaariVerification.FiniteTriangleGoldenPackedPotentialValues

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

open InnerEdge2

theorem inner3_2_checked : (checkedStep 2).r 2 3 = nextInner 2 := by
  rw [(third_reciprocals 2).1, innerReciprocalStepWith_third, square0_checked, square1_checked,
    square2_checked, square3_checked, term0_checked, term1_checked, term2_checked, term3_checked]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
