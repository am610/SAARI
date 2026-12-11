import SaariVerification.FiniteTriangleIndependentScale2Angle0JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local2_e (i : Fin 3) : (localTerms scalars (seedAt 1 0) (ofReplayTable table) 1).e i = (ofReplayTable table).e i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
