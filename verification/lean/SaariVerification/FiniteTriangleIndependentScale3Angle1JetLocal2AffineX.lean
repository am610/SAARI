import SaariVerification.FiniteTriangleIndependentScale3Angle1JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem affine_local2_x (i : Fin 3) : (localTerms scalars (seedAt 2 1) (ofReplayTable table) 1).x i = (ofReplayTable table).x i 2 := by
  change (seedAt 2 1).x₂ i = _
  rw [seedAt_x2_affine]
  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel


end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
