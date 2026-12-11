import SaariVerification.TrueTriplePositiveZeroPRows13Forcex0
import SaariVerification.TrueTriplePositiveZeroPRows13Forcex1
import SaariVerification.TrueTriplePositiveZeroPRows13Forcex2
import SaariVerification.TrueTriplePositiveZeroPRows13Forcey0
import SaariVerification.TrueTriplePositiveZeroPRows13Forcey1
import SaariVerification.TrueTriplePositiveZeroPRows13Forcey2

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

theorem innerForce13x_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior13) (ofRows prior13).x (ofRows prior13).y 12 e) =
      innerForce13x := by
  funext i
  fin_cases i
  · exact innerForce13x0_checked
  · exact innerForce13x1_checked
  · exact innerForce13x2_checked

theorem innerForce13y_checked :
    (fun e => positionInnerEdgeWith (initial.scalars rational) (ofRows prior13) (ofRows prior13).y (ofRows prior13).x 12 e) =
      innerForce13y := by
  funext i
  fin_cases i
  · exact innerForce13y0_checked
  · exact innerForce13y1_checked
  · exact innerForce13y2_checked

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
