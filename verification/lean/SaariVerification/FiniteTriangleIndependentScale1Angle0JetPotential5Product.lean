import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential5Data
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentMultiplier5Check

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem potential5_Product : liftSlope denseMultiplier5 * ((rational ((0 : ℚ)+1))^6 * densePotential5) = denseArchive5 := by
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
