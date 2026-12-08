import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation7EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation7_evaluated :
    C (scalar scale7) * pair7.reduce 113 =
      quotient7.reduce 113 * pair8.reduce 113 +
        C (scalar content7) * pair9.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation7Scale relation7Left
  let b := EvaluatedBivariateIdentity.add (.mul relation7Quotient relation7Right)
    (.mul relation7Content relation7Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation7Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation7Left.expression = pair7 := rfl
  have hRight : relation7Right.expression = pair8 := rfl
  have hQuotient : relation7Quotient.expression = quotient7 := rfl
  have hRemainder : relation7Remainder.expression = pair9 := rfl
  have hScale : relation7Scale.expression.reduce 113 = C (scalar scale7) := by
    simp only [relation7Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale7]
  have hContent : relation7Content.expression.reduce 113 = C (scalar content7) := by
    simp only [relation7Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content7]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay5
