import Saari.EqualMassDimTwo.TangentSeriesPathPatterns
import Saari.EqualMassDimTwo.TangentCriticalAlgSupply

/-!
# Equal-Mass (`no_dim_two`, D2.6): pattern `D` without algebraicity hypothesis (`0 sorry`)

TeX Sections 4.14-4.15 for an inertial tangential model carrying `LeadData` (the leading
coefficient data of the concrete flow box): the algebraicity clauses of `path_false'` are
discharged by `LeadData.halgCrit_of_const` / `LeadData.halgLog_of_const`, whose premises (constant
nonzero `h = Pc 2 - Pc 0`, affine nonconstant `p = Mc 1 - Mc 0`, vanishing lower coefficients) are
exactly those supplied by the reduction.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open DimTwoGraphs

variable {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]
variable {P : FlowCoeff C F} {m : ℤ}

/-- **Sections 4.14-4.15, canonical labelling, weak algebraicity hypotheses** (`path_false'` with
the three open cases closed). -/
theorem TangentInertialModel.path_false_closed' [DecidableEq F] (T : TangentInertialModel P m)
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ))) : False :=
  T.path_false' hPm hMm hvar halgCrit halgLog (fun H => PathAdjacentCrit.false H)
    (fun H => PathEndsLog.false H) (fun H => PathCriticalAlg.false (puiseuxSupply P) H)

/-- **Sections 4.14-4.15, canonical labelling, for a model with leading-coefficient data**: no
algebraicity hypothesis. -/
theorem LeadData.path_false [DecidableEq F] {T : TangentInertialModel P m} (D : LeadData T)
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0)) : False := by
  have hne : T.Pc 2 ≠ T.Pc 0 := by
    intro h
    have h' : eqMask T.Pc 1 = true := by
      unfold eqMask
      exact decide_eq_true (show T.Pc 0 = T.Pc 2 from h.symm)
    exact absurd ((hPm 1).mp h') (by decide)
  exact T.path_false_closed' hPm hMm hvar
    (fun s hs _ _ _ hm hdh hdx hddx hlow =>
      D.halgCrit_of_const (by omega) hne hdh hdx hddx s hlow)
    (fun s t ht _ _ _ _ hm hdh hdx hddx hlow =>
      D.halgLog_of_const (by omega) hne hdh hdx hddx t hlow)

/-- **Hypothesis `hD` of `no_complementary_pole` (TeX 4.14-4.15)** for an inertial tangential
model with leading-coefficient data: from `T.VarZ` alone. -/
theorem TangentInertialModel.hD_lead [DecidableEq F] (T : TangentInertialModel P m)
    (hL : Nonempty (LeadData T)) (hvar : T.VarZ) :
    PatternD (eqMask T.Pc) (eqMask T.Mc) → False := by
  intro hpat
  obtain ⟨D⟩ := hL
  obtain ⟨T', hT', hPm, hMm⟩ := T.exists_path_canonical hpat
  obtain ⟨σ, rfl | rfl⟩ := hT'
  · exact (D.relabel σ).path_false hPm hMm
      (fun h => ((T.varZ_relabel σ).mpr hvar).not_const ⟨fun i => (h i).1, fun i => (h i).2⟩)
  · exact (D.swap.relabel σ).path_false hPm hMm
      (fun h => ((T.swap.varZ_relabel σ).mpr (T.varZ_swap.mpr hvar)).not_const
        ⟨fun i => (h i).1, fun i => (h i).2⟩)

end DimTwoTangent
end Saari.EqualMass
