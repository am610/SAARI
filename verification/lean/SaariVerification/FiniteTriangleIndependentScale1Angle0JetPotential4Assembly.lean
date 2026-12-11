import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential4Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential4Product
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential4Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem potential4_assembled : multiplierValue 2 * ((rational ((0 : ℚ)+1))^5 *
    (ofReplayTable highTable).potentialCoeff 4) = rhs 2 0 0 := by
  rw [← denseMultiplier4_eq,potential4_Sum,potential4_Product,← compactRhs_eq,potential4_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
