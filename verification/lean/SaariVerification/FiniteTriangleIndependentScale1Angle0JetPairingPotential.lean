import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPairingData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetSeed TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exactRecoveryPotential : potentialRecoveryValue scalars (seedAt 0 0) (withFourthPositions scalars (seedAt 0 0) (ofReplayTable table)) = storedPotential := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
