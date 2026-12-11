import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseR0
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseR1
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseR2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
theorem staged6_r (i : Fin 3) : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 5).r i = (ofReplayTable highTable).r i 6 := by
  fin_cases i
  · exact dense6_r0
  · exact dense6_r1
  · exact dense6_r2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
