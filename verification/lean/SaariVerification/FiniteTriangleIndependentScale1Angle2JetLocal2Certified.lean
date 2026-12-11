import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal2PairingX
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal2NonresonantPositions
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal2Inner
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal2Exterior

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
theorem certified2_row : (ofReplayTable table).rowAt 2 =
    (stepWith scalars (seedAt 0 2) (ofReplayTable table) 1).rowAt 2 := by
  rw [stepWith_eq_of_localTerms _ _ _ _ pairing_local2_x local2_y local2_wPlus local2_wMinus local2_r local2_e]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
