import SaariVerification.TrueTriplePositiveZeroPRows11Forcex0
import SaariVerification.TrueTriplePositiveZeroPRows11Forcex1
import SaariVerification.TrueTriplePositiveZeroPRows11Forcex2
import SaariVerification.TrueTriplePositiveZeroPRows11Forcey0
import SaariVerification.TrueTriplePositiveZeroPRows11Forcey1
import SaariVerification.TrueTriplePositiveZeroPRows11Forcey2

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerForce11x_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior11) (ofRows prior11).x (ofRows prior11).y 10 e) =
      innerForce11x := by
  funext i
  fin_cases i
  · exact innerForce11x0_checked
  · exact innerForce11x1_checked
  · exact innerForce11x2_checked

theorem innerForce11y_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior11) (ofRows prior11).y (ofRows prior11).x 10 e) =
      innerForce11y := by
  funext i
  fin_cases i
  · exact innerForce11y0_checked
  · exact innerForce11y1_checked
  · exact innerForce11y2_checked

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
