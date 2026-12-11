import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseX0
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseX1
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseX2
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseY0
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseY1
import SaariVerification.FiniteTriangleIndependentScale1Angle2JetLocal3DenseY2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
theorem staged3_x (i : Fin 3) : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).x i = (ofReplayTable table).x i 3 := by
  fin_cases i
  · exact dense3_x0
  · exact dense3_x1
  · exact dense3_x2

theorem staged3_y (i : Fin 3) : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).y i = (ofReplayTable table).y i 3 := by
  fin_cases i
  · exact dense3_y0
  · exact dense3_y1
  · exact dense3_y2

theorem staged3_wPlus : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).wPlus = (ofReplayTable table).wPlus 3 := rfl

theorem staged3_wMinus : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).wMinus = (ofReplayTable table).wMinus 3 := rfl

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
