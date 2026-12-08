import SaariVerification.TrueTriplePositiveZeroPRows10Forcex0
import SaariVerification.TrueTriplePositiveZeroPRows10Forcex1
import SaariVerification.TrueTriplePositiveZeroPRows10Forcex2
import SaariVerification.TrueTriplePositiveZeroPRows10Forcey0
import SaariVerification.TrueTriplePositiveZeroPRows10Forcey1
import SaariVerification.TrueTriplePositiveZeroPRows10Forcey2

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerForce10x_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior10) (ofRows prior10).x (ofRows prior10).y 9 e) =
      innerForce10x := by
  funext i
  fin_cases i
  · exact innerForce10x0_checked
  · exact innerForce10x1_checked
  · exact innerForce10x2_checked

theorem innerForce10y_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior10) (ofRows prior10).y (ofRows prior10).x 9 e) =
      innerForce10y := by
  funext i
  fin_cases i
  · exact innerForce10y0_checked
  · exact innerForce10y1_checked
  · exact innerForce10y2_checked

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
