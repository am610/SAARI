import SaariVerification.FiniteTriangleIndependentScale2Angle0JetPairingData
import SaariVerification.FiniteTriangleIndependentScale2Angle0JetPairingPlus4
import SaariVerification.FiniteTriangleIndependentScale2Angle0JetPairingMinus4

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
open TriangleJetSeed TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exactRecoveryInertia : inertiaRecoveryValue (withFourthPositions scalars (seedAt 1 0) (ofReplayTable table)) = storedInertia := by
  unfold withFourthPositions
  simp only [exactPlus4,exactMinus4]
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
