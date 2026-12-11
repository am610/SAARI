import SaariVerification.FiniteTriangleIndependentScale1Angle4JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle4
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem local3_x (i : Fin 3) : (localTerms scalars (seedAt 0 4) (ofReplayTable table) 2).x i = (ofReplayTable table).x i 3 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local3_y (i : Fin 3) : (localTerms scalars (seedAt 0 4) (ofReplayTable table) 2).y i = (ofReplayTable table).y i 3 := by
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel

theorem local3_wPlus : (localTerms scalars (seedAt 0 4) (ofReplayTable table) 2).wPlus = (ofReplayTable table).wPlus 3 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

theorem local3_wMinus : (localTerms scalars (seedAt 0 4) (ofReplayTable table) 2).wMinus = (ofReplayTable table).wMinus 3 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle4
