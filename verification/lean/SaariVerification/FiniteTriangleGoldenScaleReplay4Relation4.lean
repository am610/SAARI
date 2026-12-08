import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row4
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4Row5

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr Relation4Rows

theorem relation4 :
    C (scalar scale4) * pair4.reduce 89 =
      quotient4.reduce 89 * pair5.reduce 89 + C (scalar content4) * pair6.reduce 89 := by
  have hRow (i : Fin 6) : (leftRow i).reduce 89 = (rightRow i).reduce 89 := by
    fin_cases i
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
  let lhs := BivariateIdentityExpr.mul (.rows [scale4]) pair4
  let rhs := BivariateIdentityExpr.add (.mul quotient4 pair5) (.mul (.rows [content4]) pair6)
  have h : lhs.reduce 89 = rhs.reduce 89 := by
    apply reduce_eq_of_coefficient_prefix 89 5 lhs rhs (by decide) (by decide)
    intro j hj
    have he := hRow ⟨j, by omega⟩
    change (leftRow j).reduce 89 = (rightRow j).reduce 89 at he
    rw [leftRow_eq, rightRow_eq] at he
    simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using C_injective he
  simpa only [lhs, rhs, reduce_mul, reduce_add, reduce_rows_singleton] using h

end SaariVerification.FiniteTriangleGoldenScaleReplay4
