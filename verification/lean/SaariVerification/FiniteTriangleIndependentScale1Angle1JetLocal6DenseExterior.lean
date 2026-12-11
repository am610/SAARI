import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseE0
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseE1
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal6DenseE2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
theorem staged6_e (i : Fin 3) : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 5).e i = (ofReplayTable highTable).e i 6 := by
  fin_cases i
  · exact dense6_e0
  · exact dense6_e1
  · exact dense6_e2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
