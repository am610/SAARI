import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential2Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential2Product
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential2Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem potential2_assembled : multiplierValue 0 * ((rational ((0 : ℚ)+1))^3 *
    (ofReplayTable table).potentialCoeff 2) = rhs 0 0 0 := by
  rw [← denseMultiplier2_eq,potential2_Sum,potential2_Product,← compactRhs_eq,potential2_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
