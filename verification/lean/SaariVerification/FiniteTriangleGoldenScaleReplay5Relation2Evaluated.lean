import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedScale
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedLeft
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedQuotient
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedRight
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedContent
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedRemainder
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation2EvaluatedCarry

namespace SaariVerification.FiniteTriangleGoldenScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation2_evaluated :
    C (scalar scale2) * pair2.reduce 89 =
      quotient2.reduce 89 * pair3.reduce 89 +
        C (scalar content2) * pair4.reduce 89 := by
  let a := EvaluatedBivariateIdentity.mul relation2Scale relation2Left
  let b := EvaluatedBivariateIdentity.add (.mul relation2Quotient relation2Right)
    (.mul relation2Content relation2Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 89 a b relation2Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation2Left.expression = pair2 := rfl
  have hRight : relation2Right.expression = pair3 := rfl
  have hQuotient : relation2Quotient.expression = quotient2 := rfl
  have hRemainder : relation2Remainder.expression = pair4 := rfl
  have hScale : relation2Scale.expression.reduce 89 = C (scalar scale2) := by
    simp only [relation2Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale2]
  have hContent : relation2Content.expression.reduce 89 = C (scalar content2) := by
    simp only [relation2Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content2]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleGoldenScaleReplay5
