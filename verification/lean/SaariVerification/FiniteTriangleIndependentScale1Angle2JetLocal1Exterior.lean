import SaariVerification.FiniteTriangleIndependentScale1Angle2JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local1_e (i : Fin 3) : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 0).e i = (ofReplayTable table).e i 1 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
