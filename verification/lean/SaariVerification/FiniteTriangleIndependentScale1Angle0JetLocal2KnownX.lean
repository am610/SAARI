import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetRow1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal2NonresonantPositions
import SaariVerification.FiniteTriangleIndependentCheckedResonance

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem prefix1_checked : AgreeThrough 1 (ofReplayTable table) (calculateWith scalars (seedAt 0 0) 1) := by
  apply replay_of_rows 0 0 table 1 row0_check
  intro m hm
  interval_cases m
  exact row1_check

theorem known_local2_x (i : Fin 3) :
    (localTerms scalars (seedAt 0 0) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  change (seedAt 0 0).x₂ i = _
  rw [seedAt_x2_of_table 0 0 table prefix1_checked local2_y local2_wPlus local2_wMinus]
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
