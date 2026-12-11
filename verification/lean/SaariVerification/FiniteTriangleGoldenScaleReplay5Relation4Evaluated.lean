import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedScale
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedLeft
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedQuotient
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedRight
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedContent
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedRemainder
import SaariVerification.FiniteTriangleGoldenScaleReplay5Relation4EvaluatedCarry

namespace SaariVerification.FiniteTriangleGoldenScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem relation4_evaluated :
    C (scalar scale4) * pair4.reduce 89 =
      quotient4.reduce 89 * pair5.reduce 89 +
        C (scalar content4) * pair6.reduce 89 := by
  let a := EvaluatedBivariateIdentity.mul relation4Scale relation4Left
  let b := EvaluatedBivariateIdentity.add (.mul relation4Quotient relation4Right)
    (.mul relation4Content relation4Remainder)
  have he := EvaluatedBivariateIdentity.reduce_eq 89 a b relation4Carry
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hLeft : relation4Left.expression = pair4 := rfl
  have hRight : relation4Right.expression = pair5 := rfl
  have hQuotient : relation4Quotient.expression = quotient4 := rfl
  have hRemainder : relation4Remainder.expression = pair6 := rfl
  have hScale : relation4Scale.expression.reduce 89 = C (scalar scale4) := by
    simp only [relation4Scale, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, scale4]
  have hContent : relation4Content.expression.reduce 89 = C (scalar content4) := by
    simp only [relation4Content, EvaluatedBivariateIdentity.expression, reduce_blocks,
      EvaluatedCoefficientBlock.coefficientLists, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, reduce_rows_singleton, scalar, content4]
  simpa only [a, b, EvaluatedBivariateIdentity.expression, reduce_mul, reduce_add, hLeft, hRight,
    hQuotient, hRemainder, hScale, hContent] using he

end SaariVerification.FiniteTriangleGoldenScaleReplay5
