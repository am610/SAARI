import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseX0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseX1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseX2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseY0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseY1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseY2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseWPlus
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetLocal5DenseWMinus

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
theorem staged5_x (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).x i = (ofReplayTable highTable).x i 5 := by
  fin_cases i
  · exact dense5_x0
  · exact dense5_x1
  · exact dense5_x2

theorem staged5_y (i : Fin 3) : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).y i = (ofReplayTable highTable).y i 5 := by
  fin_cases i
  · exact dense5_y0
  · exact dense5_y1
  · exact dense5_y2

theorem staged5_wPlus : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).wPlus = (ofReplayTable highTable).wPlus 5 := dense5_wPlus

theorem staged5_wMinus : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).wMinus = (ofReplayTable highTable).wMinus 5 := dense5_wMinus

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
