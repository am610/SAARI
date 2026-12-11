import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation0EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation0_evaluated :
    C (scalar scale0) * pair0.reduce 113 =
      quotient0.reduce 113 * pair1.reduce 113 +
        C (scalar content0) * pair2.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation0Scale relation0Left
  let b := EvaluatedBivariateIdentity.add (.mul relation0Quotient relation0Right)
    (.mul relation0Content relation0Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation0Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation0Left.expression = pair0 := rfl
  have hRight : relation0Right.expression = pair1 := rfl
  have hQuotient : relation0Quotient.expression = quotient0 := rfl
  have hRemainder : relation0Remainder.expression = pair2 := rfl
  have hScale : relation0Scale.expression.reduce 113 = C (scalar scale0) := by
    simp only [relation0Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale0]
  have hContent : relation0Content.expression.reduce 113 = C (scalar content0) := by
    simp only [relation0Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content0]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay5
