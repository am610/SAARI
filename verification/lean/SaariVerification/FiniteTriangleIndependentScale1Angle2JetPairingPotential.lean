import SaariVerification.FiniteTriangleIndependentScale1Angle2JetPairingData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetSeed TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exactRecoveryPotential : potentialRecoveryValue scalars (seedAt 0 2) (withFourthPositions scalars (seedAt 0 2) (ofReplayTable table)) = storedPotential := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
