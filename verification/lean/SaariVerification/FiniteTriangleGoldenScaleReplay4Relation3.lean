import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row4
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row5
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Row6

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr FourthRelation

theorem relation3 :
    C (scalar scale3) * pair3.reduce 89 =
      quotient3.reduce 89 * pair4.reduce 89 + C (scalar content3) * pair5.reduce 89 := by
  have hRow (i : Fin 7) : (leftRow i).reduce 89 = (rightRow i).reduce 89 := by
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
  let lhs := BivariateIdentityExpr.mul (.rows [scale3]) pair3
  let rhs := BivariateIdentityExpr.add (.mul quotient3 pair4) (.mul (.rows [content3]) pair5)
  have h : lhs.reduce 89 = rhs.reduce 89 := by
    apply reduce_eq_of_coefficient_prefix 89 6 lhs rhs (by decide) (by decide)
    intro j hj
    have he := hRow ⟨j, by omega⟩
    change (leftRow j).reduce 89 = (rightRow j).reduce 89 at he
    rw [leftRow_eq, rightRow_eq] at he
    simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using C_injective he
  simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using h

end SaariVerification.FiniteTriangleGoldenScaleReplay4
