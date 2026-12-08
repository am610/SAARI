import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixChecks

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem row2_inner_checked (i : Fin 3) : (checkedStep 1).r i 2 = coefficients.r i 2 := by
  rw [(reciprocals2 i).1]
  fin_cases i <;> decide +kernel

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
