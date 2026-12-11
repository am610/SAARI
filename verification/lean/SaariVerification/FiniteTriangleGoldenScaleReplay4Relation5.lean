import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5Row0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5Row1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5Row2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5Row3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5Row4

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr Relation5Rows

theorem relation5 :
    C (scalar scale5) * pair5.reduce 89 =
      quotient5.reduce 89 * pair6.reduce 89 + C (scalar content5) * pair7.reduce 89 := by
  have hRow (i : Fin 5) : (leftRow i).reduce 89 = (rightRow i).reduce 89 := by
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
  let lhs := BivariateIdentityExpr.mul (.rows [scale5]) pair5
  let rhs := BivariateIdentityExpr.add (.mul quotient5 pair6) (.mul (.rows [content5]) pair7)
  have h : lhs.reduce 89 = rhs.reduce 89 := by
    apply reduce_eq_of_coefficient_prefix 89 4 lhs rhs (by decide) (by decide)
    intro j hj
    have he := hRow ⟨j, by omega⟩
    change (leftRow j).reduce 89 = (rightRow j).reduce 89 at he
    rw [leftRow_eq, rightRow_eq] at he
    simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using C_injective he
  simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using h

end SaariVerification.FiniteTriangleGoldenScaleReplay4
