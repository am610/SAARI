import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseX0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseX1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseX2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseY0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseY1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal6DenseY2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged6_x (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 5).x i = (ofReplayTable highTable).x i 6 := by
  fin_cases i
  · exact dense6_x0
  · exact dense6_x1
  · exact dense6_x2

theorem staged6_y (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 5).y i = (ofReplayTable highTable).y i 6 := by
  fin_cases i
  · exact dense6_y0
  · exact dense6_y1
  · exact dense6_y2

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
