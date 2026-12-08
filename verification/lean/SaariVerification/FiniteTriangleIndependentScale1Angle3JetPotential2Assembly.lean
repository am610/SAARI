import SaariVerification.FiniteTriangleIndependentScale1Angle3JetPotential2Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle3JetPotential2Product
import SaariVerification.FiniteTriangleIndependentScale1Angle3JetPotential2Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
theorem potential2_assembled : multiplierValue 0 * ((rational ((0 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 0 3 := by
  rw [← denseMultiplier2_eq,potential2_Sum,potential2_Product,← compactRhs_eq,potential2_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
