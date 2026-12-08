import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6Row0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6Row1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6Row2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6Row3

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr Relation6Rows

theorem relation6 :
    C (scalar scale6) * pair6.reduce 89 =
      quotient6.reduce 89 * pair7.reduce 89 + C (scalar content6) * pair8.reduce 89 := by
  have hRow (i : Fin 4) : (leftRow i).reduce 89 = (rightRow i).reduce 89 := by
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
  let lhs := BivariateIdentityExpr.mul (.rows [scale6]) pair6
  let rhs := BivariateIdentityExpr.add (.mul quotient6 pair7) (.mul (.rows [content6]) pair8)
  have h : lhs.reduce 89 = rhs.reduce 89 := by
    apply reduce_eq_of_coefficient_prefix 89 3 lhs rhs (by decide) (by decide)
    intro j hj
    have he := hRow ⟨j, by omega⟩
    change (leftRow j).reduce 89 = (rightRow j).reduce 89 at he
    rw [leftRow_eq, rightRow_eq] at he
    simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using C_injective he
  simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using h

end SaariVerification.FiniteTriangleGoldenScaleReplay4
