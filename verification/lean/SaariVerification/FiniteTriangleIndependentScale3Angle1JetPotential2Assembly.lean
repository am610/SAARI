import SaariVerification.FiniteTriangleIndependentScale3Angle1JetPotential2Archive
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetPotential2Product
import SaariVerification.FiniteTriangleIndependentScale3Angle1JetPotential2Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
open TriangleJetCoefficients
theorem potential2_assembled : multiplierValue 0 * ((rational ((2 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 2 1 := by
  rw [← denseMultiplier2_eq,potential2_Sum,potential2_Product,← compactRhs_eq,potential2_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle1
