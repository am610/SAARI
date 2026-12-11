import SaariVerification.FiniteTriangleIndependentScale3Angle0JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local2_x (i : Fin 3) : (localTerms scalars (seedAt 2 0) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local2_y (i : Fin 3) : (localTerms scalars (seedAt 2 0) (ofReplayTable table) 1).y i = (ofReplayTable table).y i 2 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local2_wPlus : (localTerms scalars (seedAt 2 0) (ofReplayTable table) 1).wPlus = (ofReplayTable table).wPlus 2 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

theorem local2_wMinus : (localTerms scalars (seedAt 2 0) (ofReplayTable table) 1).wMinus = (ofReplayTable table).wMinus 2 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle0
