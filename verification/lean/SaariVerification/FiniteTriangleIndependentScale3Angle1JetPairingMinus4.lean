import SaariVerification.FiniteTriangleIndependentScale3Angle1JetPairingData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
open TriangleJetSeed TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exactMinus4 : (fourthExteriorPositionWith scalars (seedAt 2 1)).2 = storedMinus4 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
