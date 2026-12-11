import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixData
import SaariVerification.FiniteTriangleGoldenPackedJet

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

noncomputable def checkedStep (m : ℕ) : TriangleJetCoefficients ReplayRing :=
  stepWith scalars seed coefficients m

theorem row0_checked : coefficients.rowAt 0 = (ofSeed seed).rowAt 0 := by
  decide +kernel

theorem row1_checked : coefficients.rowAt 1 = (checkedStep 0).rowAt 1 := by
  decide +kernel

theorem position2_x (i : Fin 3) : (checkedStep 1).x i 2 = coefficients.x i 2 := by
  fin_cases i <;> decide +kernel

theorem position2_y (i : Fin 3) : (checkedStep 1).y i 2 = coefficients.y i 2 := by
  fin_cases i <;> decide +kernel

theorem position2_wPlus : (checkedStep 1).wPlus 2 = coefficients.wPlus 2 := by
  decide +kernel

theorem position2_wMinus : (checkedStep 1).wMinus 2 = coefficients.wMinus 2 := by
  decide +kernel

theorem reciprocals2 (i : Fin 3) :
    (checkedStep 1).r i 2 = innerReciprocalStepWith scalars coefficients coefficients 1 i ∧
      (checkedStep 1).e i 2 = exteriorReciprocalStepWith scalars coefficients coefficients 1 i := by
  refine stepWith_reciprocals_of_positions scalars seed coefficients coefficients 1 i ?_ ?_ ?_ ?_
  · intro k j hj
    interval_cases j
    · rfl
    · rfl
    · exact position2_x k
  · intro k j hj
    interval_cases j
    · rfl
    · rfl
    · exact position2_y k
  · intro j hj
    interval_cases j
    · rfl
    · rfl
    · exact position2_wPlus
  · intro j hj
    interval_cases j
    · rfl
    · rfl
    · exact position2_wMinus

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
