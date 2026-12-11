import Saari.EqualMassDimTwo.TangentSeriesPathC
import Saari.EqualMassDimTwo.TangentPathOpen
import Saari.EqualMassDimTwo.TangentCriticalPath
import Saari.EqualMassDimTwo.TangentCriticalPlace

/-!
# Equal-Mass (`no_dim_two`, D2.6): the path of three zeros, assembled (`0 sorry`)

Sections 4.14-4.15: series-level reduction (`path_false`) + open cases (`PathAdjacentCrit.false`,
`PathEndsLog.false`) + critical system (`PathCriticalAlg.false` with `puiseuxSupply`).
Remaining named hypotheses: canonical labelling masks, `hvar`, `halgCrit`, `halgLog`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open DimTwoGraphs

variable {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {m : ℤ}

/-- **Sections 4.14-4.15, canonical labelling**: no tangential inertial model has the path
pattern (ends `{0,1}`, `{2,3}` of plus type, middle `{0,2}` of minus type). -/
theorem TangentInertialModel.path_false_closed [DecidableEq F] (T : TangentInertialModel P m)
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ))) : False :=
  T.path_false hPm hMm hvar halgCrit halgLog (fun H => PathAdjacentCrit.false H)
    (fun H => PathEndsLog.false H) (fun H => PathCriticalAlg.false (puiseuxSupply P) H)

end DimTwoTangent
end Saari.EqualMass
