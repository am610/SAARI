import Saari.EqualMassDimTwo.TangentSeriesAttached
import Saari.EqualMassDimTwo.TangentAttachedOrders
import Saari.EqualMassDimTwo.TangentCriticalAttached
import Saari.EqualMassDimTwo.TangentCriticalPlace

/-!
# Equal-Mass (`no_dim_two`, D2.6): the attached nontrue triangle, assembled (`0 sorry`)

Sections 4.16-4.17 in the canonical labelling: series-level reduction (`attached_reduction`) +
coefficient-level exclusions (`Saari.EqualMassDimTwo.TangentAttachedOpen/Orders`) + critical system
(`AttachedCritical.false` with `puiseuxSupply`). Remaining named hypotheses: `hvar`, `halgA`,
`halgB`, the three order patterns with exactly one maximal triangle edge (`hinc01`, `hinc02`,
`hcomp`, series level not derived) and `hstar` (only used if those patterns produce the star case).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

variable {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {m : ℤ}

/-- The leading-coefficient cases of Section 4.16 outside `attached_pattern_excluded`'s four. -/
def AttachedOther (P : FlowCoeff C F) : Prop :=
  AttachedSelfLow P ∨ AttachedIncident P ∨ AttachedComplHigh P ∨ AttachedComplLog P ∨
    AttachedCriticalStar P

theorem attached_cases_false (hstar : CriticalStarExclusion P)
    (H : AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      AttachedOther P) : False := by
  rcases H with h | h | h | h | h | h | h | h | h
  · exact attachedCase_false P h
  · exact AttachedAffineTriangle.false h
  · exact AttachedEqualGeneric.false h
  · exact AttachedCritical.false (puiseuxSupply P) h
  · exact AttachedSelfLow.false h
  · exact AttachedIncident.false h
  · exact AttachedComplHigh.false h
  · exact AttachedComplLog.false h
  · exact AttachedCriticalStar.false_of_criticalStarExclusion hstar h

/-- **Sections 4.16-4.17, canonical labelling**, conditional on the named hypotheses. -/
theorem TangentInertialModel.attached_false_closed (T : TangentInertialModel P m)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (halgA : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attA s / (T.attB s - T.attA s)))
    (halgB : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attB s / (T.attB s - T.attA s)))
    (hinc01 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 0 s → T.OrdIs 2 s → T.OrdIs 1 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        AttachedOther P)
    (hinc02 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 1 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        AttachedOther P)
    (hcomp : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 3 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 1 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        AttachedOther P)
    (hstar : CriticalStarExclusion P) : False :=
  attached_cases_false hstar
    (T.attached_reduction (AttachedOther P) hM1 hM2 hP3 hp1 hp2 hp12 hw hvar halgA halgB
      hinc01 hinc02 hcomp)

end DimTwoTangent
end Saari.EqualMass
