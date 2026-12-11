import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingData
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingPlus4
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingMinus4

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetSeed TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exactRecoveryInertia : inertiaRecoveryValue (withFourthPositions scalars (seedAt 0 2) (ofReplayTable table)) = storedInertia := by
  unfold withFourthPositions
  simp only [exactPlus4,exactMinus4]
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
