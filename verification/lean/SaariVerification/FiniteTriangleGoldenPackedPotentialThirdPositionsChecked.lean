import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionX
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionY0
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionY1
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionY2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem third_reciprocals (i : Fin 3) :
    (checkedStep 2).r i 3 = innerReciprocalStepWith scalars coefficients positions3 2 i ∧
      (checkedStep 2).e i 3 = exteriorReciprocalStepWith scalars coefficients positions3 2 i := by
  refine stepWith_reciprocals_of_positions scalars seed coefficients positions3 2 i ?_ ?_ ?_ ?_
  · intro k j hj
    interval_cases j
    · rfl
    · rfl
    · rfl
    · exact position3_x k
  · intro k j hj
    interval_cases j
    · rfl
    · rfl
    · rfl
    · fin_cases k
      · exact position3_y0
      · exact position3_y1
      · exact position3_y2
  · intro j hj
    interval_cases j <;> rfl
  · intro j hj
    interval_cases j <;> rfl

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
