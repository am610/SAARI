import Saari.EqualMassDimTwo.TangentSeriesPathAlg
import Saari.EqualMassDimTwo.TangentSeriesAttachedAlg
import Saari.EqualMassDimTwo.TangentCriticalAlgSupplyModel

/-!
# Equal-Mass (`no_dim_two`): patterns `C`, `D` in producer form (`0 sorry`)

The universal forms `FinitePatternExclusion PatternC/PatternD` quantify over every flow box and
every inertial model, where the leading-coefficient data `LeadData` is not available. Here:

* `FinitePatternExclusionLead Pat`: the universal form with the extra premise
  `Nonempty (LeadData T)`; proved for `PatternD` unconditionally and for `PatternC` from
  `AttachedOneMaxHyp`;
* `exists_tangentInertialModel_lead_count`: the model of `exists_tangentInertialModel_lead`
  together with `T.VarZ` and the block count `h5`;
* `FinitePatternExclusionProducer Pat` (producer form of one pattern) for `PatternD`, `PatternC`;
* `finiteShapeLocalExclusions_of_lead` / `_of_oneMax`: the hypothesis `HFin` of
  `no_dim_two_of_hyps` (one flow box and one model for the four patterns);
* `no_dim_two_of_oneMax`: `no_dim_two_of_split` with `hD` removed and `hC` replaced by
  `AttachedOneMaxHyp`.
-/

namespace Saari.EqualMass
namespace DimTwoClosure

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor DimTwoCount DimTwoIndep
  DimTwoBridge

open scoped Classical in
/-- **Universal form of one finite-shape pattern exclusion for models with leading-coefficient
data**: `FinitePatternExclusion Pat` with the additional premise `Nonempty (LeadData T)`. -/
def FinitePatternExclusionLead (Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop) : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∀ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) → FB.ξ = HahnSeries.single 1 1 →
      OrderClause P FB → 0 ≤ FB.m →
      ∀ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) → T.U = (M.U0 : ℂ) → Nonempty (LeadData T) →
        T.VarZ → 5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card →
        Pat (eqMask T.Pc) (eqMask T.Mc) → False

theorem finitePatternExclusionLead_of_universal
    {Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop} (h : FinitePatternExclusion Pat) :
    FinitePatternExclusionLead Pat :=
  fun M P hX hcurve hfin FB hd hξ hord hm T hT hTU _ hvar h5 hpat =>
    h M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 hpat

/-- **Pattern `D` (TeX 4.14-4.15)** for models with leading-coefficient data: no hypothesis. -/
theorem finitePatternExclusionLead_D : FinitePatternExclusionLead PatternD := by
  classical
  intro M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5 hpat
  exact T.hD_lead hL hvar hpat

/-- **Pattern `C` (TeX 4.16-4.17)** for models with leading-coefficient data, from the named open
statement `AttachedOneMaxHyp` (TeX Section `sec:d2-tangent-attached`). -/
theorem finitePatternExclusionLead_C (hone : AttachedOneMaxHyp) :
    FinitePatternExclusionLead PatternC := by
  classical
  intro M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5 hpat
  exact T.hC_lead hL hvar
    (fun T' hrel hcan => hone M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 T' hrel hcan)
    hpat

open scoped Classical in
/-- **The producer**: at a finite-shape tangential place whose distance image is a curve, the flow
box and inertial model of `exists_tangentInertialModel_lead`, with `LeadData`, `VarZ` and the
block count `h5`. -/
theorem exists_tangentInertialModel_lead_count (M : DimTwoSurfaceModel)
    (P : DivisorialPlace ℂ M.core.L) (hX : IsTangential P.O M.core.D)
    (hcurve : HasDistanceCurve M.core P)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      OrderClause P FB ∧ 0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) ∧ T.U = (M.U0 : ℂ) ∧ Nonempty (LeadData T) ∧
        T.VarZ ∧ 5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card := by
  obtain ⟨FB, hd, hξ, hκ, hord, hm, T, hT, hTU, hL⟩ :=
    DimTwoInertial.exists_tangentInertialModel_lead M P hX hfin
  have hord' : OrderClause P FB := hord
  exact ⟨FB, hd, hξ, hκ, hord', hm, T, hT, hTU, hL, varZ_of_distanceCurve hcurve FB hord' T hT,
    five_le_blocks hcurve FB hord' T hT⟩

open scoped Classical in
/-- **Producer form of one finite-shape pattern exclusion**: there are a flow box with the clauses
of `exists_tangentInertialModel_count` and an inertial model on it (with `VarZ` and `h5`) that does
not realise the pattern. -/
def FinitePatternExclusionProducer (Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop) : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      OrderClause P FB ∧ 0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) ∧ T.U = (M.U0 : ℂ) ∧ T.VarZ ∧
        5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card ∧
        (Pat (eqMask T.Pc) (eqMask T.Mc) → False)

theorem finitePatternExclusionProducer_of_lead
    {Pat : (Fin 6 → Bool) → (Fin 6 → Bool) → Prop} (h : FinitePatternExclusionLead Pat) :
    FinitePatternExclusionProducer Pat := by
  intro M P hX hcurve hfin
  obtain ⟨FB, hd, hξ, hκ, hord, hm, T, hT, hTU, hL, hvar, h5⟩ :=
    exists_tangentInertialModel_lead_count M P hX hcurve hfin
  exact ⟨FB, hd, hξ, hκ, hord, hm, T, hT, hTU, hvar, h5,
    h M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5⟩

/-- **Pattern `D` (TeX 4.14-4.15) in producer form**: no hypothesis. -/
theorem finitePatternExclusionProducer_D : FinitePatternExclusionProducer PatternD :=
  finitePatternExclusionProducer_of_lead finitePatternExclusionLead_D

/-- **Pattern `C` (TeX 4.16-4.17) in producer form**, from `AttachedOneMaxHyp`. -/
theorem finitePatternExclusionProducer_C (hone : AttachedOneMaxHyp) :
    FinitePatternExclusionProducer PatternC :=
  finitePatternExclusionProducer_of_lead (finitePatternExclusionLead_C hone)

/-- **`HFin` from the four pattern exclusions for models with leading-coefficient data** (one flow
box and one inertial model, those of `exists_tangentInertialModel_lead`, for the four patterns). -/
theorem finiteShapeLocalExclusions_of_lead
    (hA : FinitePatternExclusionLead PatternA) (hB : FinitePatternExclusionLead PatternB)
    (hC : FinitePatternExclusionLead PatternC) (hD : FinitePatternExclusionLead PatternD) :
    FiniteShapeLocalExclusions := by
  intro M P hX hcurve hfin
  obtain ⟨FB, hd, hξ, -, hord, hm, T, hT, hTU, hL, hvar, h5⟩ :=
    exists_tangentInertialModel_lead_count M P hX hcurve hfin
  exact ⟨LaurentSeries ℂ, inferInstance, inferInstance, FB, T, hord, hT,
    hA M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5,
    hB M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5,
    hC M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5,
    hD M P hX hcurve hfin FB hd hξ hord hm T hT hTU hL hvar h5⟩

/-- **`HFin` with patterns `C`, `D` discharged**: from the universal exclusions of patterns `A`,
`B` and the named statement `AttachedOneMaxHyp`. -/
theorem finiteShapeLocalExclusions_of_oneMax
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB)
    (hone : AttachedOneMaxHyp) : FiniteShapeLocalExclusions :=
  finiteShapeLocalExclusions_of_lead (finitePatternExclusionLead_of_universal hA)
    (finitePatternExclusionLead_of_universal hB) (finitePatternExclusionLead_C hone)
    finitePatternExclusionLead_D

/-- `no_dim_two_of_split` with pattern `D` discharged and pattern `C` reduced to
`AttachedOneMaxHyp`. -/
theorem no_dim_two_of_oneMax
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB)
    (hone : AttachedOneMaxHyp)
    (hS : InfiniteStarExclusion) (hF : InfiniteFourAdjExclusion) :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 2 → False :=
  no_dim_two_of_hyps hno1 H3 (finiteShapeLocalExclusions_of_oneMax hA hB hone)
    (infiniteShapeLocalExclusions_of_split hS hF)

end DimTwoClosure
end Saari.EqualMass
