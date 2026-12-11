import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseE0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseE1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseE2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged5_e (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).e i = (ofReplayTable highTable).e i 5 := by
  fin_cases i
  · exact dense5_e0
  · exact dense5_e1
  · exact dense5_e2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
