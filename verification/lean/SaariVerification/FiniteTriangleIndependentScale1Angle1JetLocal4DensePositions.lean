import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseX0
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseX1
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseX2
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseY0
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseY1
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseY2
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseWPlus
import SaariVerification.FiniteTriangleIndependentScale1Angle1JetLocal4DenseWMinus

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
theorem staged4_x (i : Fin 3) : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 3).x i = (ofReplayTable highTable).x i 4 := by
  fin_cases i
  · exact dense4_x0
  · exact dense4_x1
  · exact dense4_x2

theorem staged4_y (i : Fin 3) : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 3).y i = (ofReplayTable highTable).y i 4 := by
  fin_cases i
  · exact dense4_y0
  · exact dense4_y1
  · exact dense4_y2

theorem staged4_wPlus : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 3).wPlus = (ofReplayTable highTable).wPlus 4 := dense4_wPlus

theorem staged4_wMinus : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 3).wMinus = (ofReplayTable highTable).wMinus 4 := dense4_wMinus

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
