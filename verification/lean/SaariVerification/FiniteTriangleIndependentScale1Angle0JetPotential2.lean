import SaariVerification.FiniteTriangleIndependentScale1Angle0JetData
import SaariVerification.FiniteTriangleIndependentEqualityCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem potential2_check : multiplierValue 0 * ((rational ((0 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 0 0 := by
  apply eq_of_equalSample
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
