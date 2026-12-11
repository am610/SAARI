import SaariVerification.FiniteTriangleIndependentScale1Angle3JetLocal2Positions
import SaariVerification.FiniteTriangleIndependentScale1Angle3JetLocal2Inner
import SaariVerification.FiniteTriangleIndependentScale1Angle3JetLocal2Exterior

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local2_row : (ofReplayTable table).rowAt 2 = (stepWith scalars (seedAt 0 3) (ofReplayTable table) 1).rowAt 2 := by
  rw [stepWith_eq_of_localTerms _ _ _ _ local2_x local2_y local2_wPlus local2_wMinus local2_r local2_e]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
