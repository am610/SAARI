import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionsChecked
import SaariVerification.FiniteTriangleGoldenPackedPotentialValues

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem inner3_0_checked : (checkedStep 2).r 0 3 = nextInner 0 := by
  rw [(third_reciprocals 0).1]
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
