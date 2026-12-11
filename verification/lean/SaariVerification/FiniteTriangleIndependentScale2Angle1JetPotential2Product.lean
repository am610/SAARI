import SaariVerification.FiniteTriangleIndependentScale2Angle1JetPotential2Data
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentMultiplier2Check

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle1
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem potential2_Product : liftSlope denseMultiplier2 * ((rational ((1 : ℚ)+1))^3 * densePotential2) = denseArchive2 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle1
