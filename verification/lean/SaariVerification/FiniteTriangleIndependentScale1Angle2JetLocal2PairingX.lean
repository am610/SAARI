import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingInertia
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingPotential
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetRow0
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal1
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal2NonresonantPositions
import SaariVerification.FiniteTriangleIndependentCheckedResonance

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem pairing_prefix1 : AgreeThrough 1 (ofReplayTable table) (calculateWith scalars (seedAt 0 2) 1) := by
  apply replay_of_rows 0 2 table 1 row0_check
  intro m hm
  interval_cases m
  exact local1_row

theorem pairing_local2_x (i : Fin 3) :
    (localTerms scalars (seedAt 0 2) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  change (seedAt 0 2).x₂ i = _
  rw [seedAt_x2_of_table 0 2 table pairing_prefix1 local2_y local2_wPlus local2_wMinus]
  unfold recoveredFromTable
  rw [TriangleJetSeed.recoverFromPairings_eq,exactRecoveryInertia,exactRecoveryPotential]
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
