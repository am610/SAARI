import SaariVerification.FiniteTriangleIndependentScale2Angle2JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local1_x (i : Fin 3) : (localTerms scalars (seedAt 1 2) (ofReplayTable table) 0).x i = (ofReplayTable table).x i 1 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local1_y (i : Fin 3) : (localTerms scalars (seedAt 1 2) (ofReplayTable table) 0).y i = (ofReplayTable table).y i 1 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local1_wPlus : (localTerms scalars (seedAt 1 2) (ofReplayTable table) 0).wPlus = (ofReplayTable table).wPlus 1 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

theorem local1_wMinus : (localTerms scalars (seedAt 1 2) (ofReplayTable table) 0).wMinus = (ofReplayTable table).wMinus 1 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle2
