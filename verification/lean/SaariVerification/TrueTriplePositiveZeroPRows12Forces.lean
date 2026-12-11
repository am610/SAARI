import SaariVerification.TrueTriplePositiveZeroPRows12Forcex0
import SaariVerification.TrueTriplePositiveZeroPRows12Forcex1
import SaariVerification.TrueTriplePositiveZeroPRows12Forcex2
import SaariVerification.TrueTriplePositiveZeroPRows12Forcey0
import SaariVerification.TrueTriplePositiveZeroPRows12Forcey1
import SaariVerification.TrueTriplePositiveZeroPRows12Forcey2

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerForce12x_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior12) (ofRows prior12).x (ofRows prior12).y 11 e) =
      innerForce12x := by
  funext i
  fin_cases i
  · exact innerForce12x0_checked
  · exact innerForce12x1_checked
  · exact innerForce12x2_checked

theorem innerForce12y_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior12) (ofRows prior12).y (ofRows prior12).x 11 e) =
      innerForce12y := by
  funext i
  fin_cases i
  · exact innerForce12y0_checked
  · exact innerForce12y1_checked
  · exact innerForce12y2_checked

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
