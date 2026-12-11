import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseR0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseR1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseR2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged5_r (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).r i = (ofReplayTable highTable).r i 5 := by
  fin_cases i
  · exact dense5_r0
  · exact dense5_r1
  · exact dense5_r2
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
