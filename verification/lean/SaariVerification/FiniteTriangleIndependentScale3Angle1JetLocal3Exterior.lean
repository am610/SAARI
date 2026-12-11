import SaariVerification.FiniteTriangleIndependentScale3Angle1JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local3_e (i : Fin 3) : (localTerms scalars (seedAt 2 1) (ofReplayTable table) 2).e i = (ofReplayTable table).e i 3 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
