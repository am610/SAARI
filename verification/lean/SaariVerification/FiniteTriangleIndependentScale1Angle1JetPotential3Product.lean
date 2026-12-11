import SaariVerification.FiniteTriangleIndependentScale1Angle1JetPotential3Data
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentMultiplier3Check

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem potential3_Product : liftSlope denseMultiplier3 * ((rational ((0 : ℚ)+1))^4 * densePotential3) = denseArchive3 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
