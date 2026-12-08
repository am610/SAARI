import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal1Positions
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal1Inner
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal1Exterior

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local1_row : (ofReplayTable table).rowAt 1 = (stepWith scalars (seedAt 0 1) (ofReplayTable table) 0).rowAt 1 := by
  rw [stepWith_eq_of_localTerms _ _ _ _ local1_x local1_y local1_wPlus local1_wMinus local1_r local1_e]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
