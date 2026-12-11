import SaariVerification.FiniteTriangleIndependentScale2Angle1JetPotential2Archive
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetPotential2Product
import SaariVerification.FiniteTriangleIndependentScale2Angle1JetPotential2Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle1
open TriangleJetCoefficients
theorem potential2_assembled : multiplierValue 0 * ((rational ((1 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 1 1 := by
  rw [← denseMultiplier2_eq,potential2_Sum,potential2_Product,← compactRhs_eq,potential2_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle1
