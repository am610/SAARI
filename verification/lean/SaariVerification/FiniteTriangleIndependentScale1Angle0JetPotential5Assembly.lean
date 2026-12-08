import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential5Archive
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential5Product
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetPotential5Sum

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem potential5_assembled : multiplierValue 3 * ((rational ((0 : ℚ)+1))^6 *
    (ofReplayTable highTable).potentialCoeff 5) = rhs 3 0 0 := by
  rw [← denseMultiplier5_eq,potential5_Sum,potential5_Product,← compactRhs_eq,potential5_Archive]
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
