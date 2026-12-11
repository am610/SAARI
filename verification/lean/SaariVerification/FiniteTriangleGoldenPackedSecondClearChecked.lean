import SaariVerification.FiniteTriangleGoldenPackedSecondClear

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem clearedRecordedPotential_eq_normalized :
    clearedRecordedPotential = normalizedPackedSecondPotential := by
  decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
