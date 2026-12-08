import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation6EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation6_evaluated :
    C (scalar scale6) * pair6.reduce 113 =
      quotient6.reduce 113 * pair7.reduce 113 +
        C (scalar content6) * pair8.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation6Scale relation6Left
  let b := EvaluatedBivariateIdentity.add (.mul relation6Quotient relation6Right)
    (.mul relation6Content relation6Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation6Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation6Left.expression = pair6 := rfl
  have hRight : relation6Right.expression = pair7 := rfl
  have hQuotient : relation6Quotient.expression = quotient6 := rfl
  have hRemainder : relation6Remainder.expression = pair8 := rfl
  have hScale : relation6Scale.expression.reduce 113 = C (scalar scale6) := by
    simp only [relation6Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale6]
  have hContent : relation6Content.expression.reduce 113 = C (scalar content6) := by
    simp only [relation6Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content6]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay5
