import SaariVerification.FiniteTriangleIndependentScale1Angle0JetData
import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck
import SaariVerification.FiniteTriangleIndependentMultiplier2Check
import SaariVerification.FiniteTriangleIndependentCompactArchive

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem potential2_compact_check : multiplierValue 0 * ((rational ((0 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 0 0 := by
  rw [← denseMultiplier2_eq,← compactRhs_eq]
  apply eq_of_equalWithDen denseDen denseDen_eq
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
