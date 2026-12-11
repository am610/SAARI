import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential4Data
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentMultiplier4Check

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem potential4_Product : liftSlope denseMultiplier4 * ((rational ((0 : ℚ)+1))^5 * densePotential4) = denseArchive4 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
