import Saari.EqualMassDimTwo.TangentSeriesAttachedPatterns
import Saari.EqualMassDimTwo.TangentCriticalAlgSupply

/-!
# Equal-Mass (`no_dim_two`): pattern `C` without algebraicity hypothesis (`0 sorry`)

TeX Sections 4.16-4.17 for an inertial tangential model carrying `LeadData`: the algebraicity
clauses of `attached_reduction'` are discharged by `LeadData.halgAB_of_const` (premises: constant
nonzero `w = Mc 3 - Mc 0`, nonconstant `p = Pc 1 - Pc 0`, vanishing lower coefficients, all
supplied by the reduction). The only remaining named hypothesis is the one-maximal-triangle-edge
reduction (`AttachedOneMax`, TeX Section `sec:d2-tangent-attached`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open DimTwoGraphs

variable {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {m : ℤ}

/-- **Named statement (not proved in this file) (TeX Section `sec:d2-tangent-attached`)** for one model in the canonical labelling of pattern
`C`: the series-level reduction for the order patterns in which the attached edge `2` and exactly
one triangle edge (`0`, `1`: incident; `3`: complementary) have the maximal order `s`, the two
other triangle edges a common order `t < s`. (The body of `DimTwoClosure.AttachedOneMaxHyp`.) -/
def TangentInertialModel.AttachedOneMax (T : TangentInertialModel P m) : Prop :=
  (∀ s t : ℕ, 0 < t → t < s → T.OrdIs 0 s → T.OrdIs 2 s → T.OrdIs 1 t → T.OrdIs 3 t →
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      AttachedOther P) ∧
  (∀ s t : ℕ, 0 < t → t < s → T.OrdIs 1 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 3 t →
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      AttachedOther P) ∧
  (∀ s t : ℕ, 0 < t → t < s → T.OrdIs 3 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 1 t →
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      AttachedOther P)

/-- **Sections 4.16-4.17, canonical labelling, for a model with leading-coefficient data**: no
algebraicity hypothesis. -/
theorem LeadData.attached_false {T : TangentInertialModel P m} (D : LeadData T)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (hone : T.AttachedOneMax) (hstar : CriticalStarExclusion P) : False :=
  attached_cases_false hstar
    (T.attached_reduction' (AttachedOther P) hM1 hM2 hP3 hp1 hp2 hp12 hw hvar
      (fun s _ _ _ _ _ _ hdw hdx l1 l2 => (D.halgAB_of_const hw hdw hdx s l1 l2).1)
      (fun s _ _ _ _ _ _ hdw hdx l1 l2 => (D.halgAB_of_const hw hdw hdx s l1 l2).2)
      hone.1 hone.2.1 hone.2.2)

/-- **Hypothesis `hC` of `no_complementary_pole` (TeX 4.16-4.17)** for an inertial tangential
model with leading-coefficient data: from `T.VarZ` and the one-maximal-edge reduction for the
canonical relabellings. -/
theorem TangentInertialModel.hC_lead [DecidableEq F] (T : TangentInertialModel P m)
    (hL : Nonempty (LeadData T)) (hvar : T.VarZ)
    (hone : ∀ T' : TangentInertialModel P m,
      (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) →
      T'.AttachedCanonical → T'.AttachedOneMax) :
    PatternC (eqMask T.Pc) (eqMask T.Mc) → False := by
  intro hpat
  obtain ⟨D⟩ := hL
  obtain ⟨T', hrel, hcan⟩ := T.exists_attached_canonical hpat
  have h1 := hone T' hrel hcan
  obtain ⟨hM1, hM2, hP3, hp1, hp2, hp12, hw⟩ := hcan
  obtain ⟨σ, rfl | rfl⟩ := hrel
  · exact (D.relabel σ).attached_false hM1 hM2 hP3 hp1 hp2 hp12 hw
      ((T.relabel σ).hvar_attached hM1 hM2 hP3 hp2 ((T.varZ_relabel σ).mpr hvar)) h1
      (criticalStarExclusion P)
  · exact (D.swap.relabel σ).attached_false hM1 hM2 hP3 hp1 hp2 hp12 hw
      ((T.swap.relabel σ).hvar_attached hM1 hM2 hP3 hp2
        ((T.swap.varZ_relabel σ).mpr (T.varZ_swap.mpr hvar))) h1
      (criticalStarExclusion P)

end DimTwoTangent
end Saari.EqualMass
