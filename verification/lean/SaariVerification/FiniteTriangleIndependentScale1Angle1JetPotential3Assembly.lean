import SaariVerification.FiniteTriangleIndependentScale1Angle1JetPotential3Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetPotential3Product
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetPotential3Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
theorem potential3_assembled : multiplierValue 1 * ((rational ((0 : ℚ)+1))^4 *
    (ofReplayTable highTable).potentialCoeff 3) = rhs 1 0 1 := by
  rw [← denseMultiplier3_eq,potential3_Sum,potential3_Product,← compactRhs_eq,potential3_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
