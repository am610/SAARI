import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation1_evaluated :
    C (scalar scale1) * pair1.reduce 113 =
      quotient1.reduce 113 * pair2.reduce 113 +
        C (scalar content1) * pair3.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation1Scale relation1Left
  let b := EvaluatedBivariateIdentity.add (.mul relation1Quotient relation1Right)
    (.mul relation1Content relation1Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation1Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation1Left.expression = pair1 := rfl
  have hRight : relation1Right.expression = pair2 := rfl
  have hQuotient : relation1Quotient.expression = quotient1 := rfl
  have hRemainder : relation1Remainder.expression = pair3 := rfl
  have hScale : relation1Scale.expression.reduce 113 = C (scalar scale1) := by
    simp only [relation1Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale1]
  have hContent : relation1Content.expression.reduce 113 = C (scalar content1) := by
    simp only [relation1Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content1]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay4
