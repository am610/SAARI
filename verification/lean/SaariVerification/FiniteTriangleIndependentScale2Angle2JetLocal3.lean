import SaariVerification.FiniteTriangleIndependentScale2Angle2JetLocal3Positions
import SaariVerification.FiniteTriangleIndependentScale2Angle2JetLocal3Inner
import SaariVerification.FiniteTriangleIndependentScale2Angle2JetLocal3Exterior

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local3_row : (ofReplayTable table).rowAt 3 = (stepWith scalars (seedAt 1 2) (ofReplayTable table) 2).rowAt 3 := by
  rw [stepWith_eq_of_localTerms _ _ _ _ local3_x local3_y local3_wPlus local3_wMinus local3_r local3_e]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
