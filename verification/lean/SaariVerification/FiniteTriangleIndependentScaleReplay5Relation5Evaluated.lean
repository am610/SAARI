import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay5Relation5EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation5_evaluated :
    C (scalar scale5) * pair5.reduce 113 =
      quotient5.reduce 113 * pair6.reduce 113 +
        C (scalar content5) * pair7.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation5Scale relation5Left
  let b := EvaluatedBivariateIdentity.add (.mul relation5Quotient relation5Right)
    (.mul relation5Content relation5Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation5Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation5Left.expression = pair5 := rfl
  have hRight : relation5Right.expression = pair6 := rfl
  have hQuotient : relation5Quotient.expression = quotient5 := rfl
  have hRemainder : relation5Remainder.expression = pair7 := rfl
  have hScale : relation5Scale.expression.reduce 113 = C (scalar scale5) := by
    simp only [relation5Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale5]
  have hContent : relation5Content.expression.reduce 113 = C (scalar content5) := by
    simp only [relation5Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content5]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay5
