import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential3Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential3Product
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential3Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem potential3_assembled : multiplierValue 1 * ((rational ((0 : ℚ)+1))^4 *
    (ofReplayTable highTable).potentialCoeff 3) = rhs 1 0 0 := by
  rw [← denseMultiplier3_eq,potential3_Sum,potential3_Product,← compactRhs_eq,potential3_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
