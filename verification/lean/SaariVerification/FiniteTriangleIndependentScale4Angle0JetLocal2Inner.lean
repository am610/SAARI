import SaariVerification.FiniteTriangleIndependentScale4Angle0JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale4Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local2_r (i : Fin 3) : (localTerms scalars (seedAt 3 0) (ofReplayTable table) 1).r i = (ofReplayTable table).r i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale4Angle0
