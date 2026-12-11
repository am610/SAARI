import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedScale
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedLeft
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedQuotient
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedRight
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedContent
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedRemainder
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3EvaluatedCarry

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation3_evaluated :
    C (scalar scale3) * pair3.reduce 113 =
      quotient3.reduce 113 * pair4.reduce 113 +
        C (scalar content3) * pair5.reduce 113 := by
  let a := EvaluatedBivariateIdentity.mul relation3Scale relation3Left
  let b := EvaluatedBivariateIdentity.add (.mul relation3Quotient relation3Right)
    (.mul relation3Content relation3Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 113 a b relation3Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation3Left.expression = pair3 := rfl
  have hRight : relation3Right.expression = pair4 := rfl
  have hQuotient : relation3Quotient.expression = quotient3 := rfl
  have hRemainder : relation3Remainder.expression = pair5 := rfl
  have hScale : relation3Scale.expression.reduce 113 = C (scalar scale3) := by
    simp only [relation3Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale3]
  have hContent : relation3Content.expression.reduce 113 = C (scalar content3) := by
    simp only [relation3Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content3]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleIndependentScaleReplay4
