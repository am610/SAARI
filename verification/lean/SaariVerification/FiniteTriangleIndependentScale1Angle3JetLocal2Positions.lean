import SaariVerification.FiniteTriangleIndependentScale1Angle3JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local2_x (i : Fin 3) : (localTerms scalars (seedAt 0 3) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local2_y (i : Fin 3) : (localTerms scalars (seedAt 0 3) (ofReplayTable table) 1).y i = (ofReplayTable table).y i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local2_wPlus : (localTerms scalars (seedAt 0 3) (ofReplayTable table) 1).wPlus = (ofReplayTable table).wPlus 2 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

theorem local2_wMinus : (localTerms scalars (seedAt 0 3) (ofReplayTable table) 1).wMinus = (ofReplayTable table).wMinus 2 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
