import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseR0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseR1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal4DenseR2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged4_r (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).r i = (ofReplayTable highTable).r i 4 := by
  fin_cases i
  · exact dense4_r0
  · exact dense4_r1
  · exact dense4_r2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
