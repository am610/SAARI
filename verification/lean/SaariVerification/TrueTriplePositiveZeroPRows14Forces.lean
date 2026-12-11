import SaariVerification.TrueTriplePositiveZeroPRows14Forcex0
import SaariVerification.TrueTriplePositiveZeroPRows14Forcex1
import SaariVerification.TrueTriplePositiveZeroPRows14Forcex2
import SaariVerification.TrueTriplePositiveZeroPRows14Forcey0
import SaariVerification.TrueTriplePositiveZeroPRows14Forcey1
import SaariVerification.TrueTriplePositiveZeroPRows14Forcey2

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerForce14x_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior14) (ofRows prior14).x (ofRows prior14).y 13 e) =
      innerForce14x := by
  funext i
  fin_cases i
  · exact innerForce14x0_checked
  · exact innerForce14x1_checked
  · exact innerForce14x2_checked

theorem innerForce14y_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior14) (ofRows prior14).y (ofRows prior14).x 13 e) =
      innerForce14y := by
  funext i
  fin_cases i
  · exact innerForce14y0_checked
  · exact innerForce14y1_checked
  · exact innerForce14y2_checked

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
