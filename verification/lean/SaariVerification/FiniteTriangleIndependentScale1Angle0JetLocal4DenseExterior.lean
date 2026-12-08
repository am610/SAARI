import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseE0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseE1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseE2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged4_e (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).e i = (ofReplayTable highTable).e i 4 := by
  fin_cases i
  · exact dense4_e0
  · exact dense4_e1
  · exact dense4_e2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
