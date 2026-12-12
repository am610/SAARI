import Saari.EqualMassDimTwo.TangentSeriesAttachedOne
import Saari.EqualMassDimTwo.TangentCriticalProducer

/-!
# Equal-Mass (`no_dim_two`): `AttachedOneMaxHyp` proved; pattern `C` closed (`0 sorry`)

`AttachedOneMaxHyp` (TeX Section `sec:d2-tangent-attached`, attached edge and exactly one triangle edge maximal) from the
series-level derivation of `Saari.EqualMassDimTwo.TangentSeriesAttachedOne`, and the closure forms that
take only `FinitePatternExclusion PatternA` and `FinitePatternExclusion PatternB` as hypotheses.
-/

namespace Saari.EqualMass
namespace DimTwoClosure

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor DimTwoCount DimTwoIndep

/-- **`AttachedOneMaxHyp` (TeX Section `sec:d2-tangent-attached`)**, unconditional. -/
theorem attachedOneMaxHyp : AttachedOneMaxHyp := by
  classical
  intro M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 T' hrel hcan
  have hvar' : T'.VarZ := by
    obtain ⟨σ, rfl | rfl⟩ := hrel
    · exact (T.varZ_relabel σ).mpr hvar
    · exact (T.swap.varZ_relabel σ).mpr (T.varZ_swap.mpr hvar)
  obtain ⟨hM1, hM2, hP3, hp1, hp2, hp12, hw⟩ := hcan
  have hv := T'.hvar_attached hM1 hM2 hP3 hp2 hvar'
  refine ⟨fun s t ht hts o0 o2 o1 o3 => ?_, fun s t ht hts o1 o2 o0 o3 => ?_,
    fun s t ht hts o3 o2 o0 o1 => ?_⟩
  · rcases T'.attached_inc01 ht hts o0 o2 o1 o3 hM1 hM2 hP3 hp1 hp2 hp12 hw hv with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases T'.attached_inc02 ht hts o1 o2 o0 o3 hM1 hM2 hP3 hp1 hp2 hp12 hw hv with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases T'.attached_comp ht hts o3 o2 o0 o1 hM1 hM2 hP3 hp1 hp2 hp12 hw hv with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- Pattern `C` in universal form, from the algebraicity clauses alone. -/
theorem finitePatternExclusion_C_of_alg (halg : AttachedAlgHyp) :
    FinitePatternExclusion PatternC :=
  finitePatternExclusion_C halg attachedOneMaxHyp

/-- **R2 (`FiniteShapeLocalExclusions`)** from patterns `A` and `B` alone. -/
theorem finiteShapeLocalExclusions_of_AB
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB) :
    FiniteShapeLocalExclusions :=
  finiteShapeLocalExclusions_of_oneMax hA hB attachedOneMaxHyp

/-- `no_dim_two_of_oneMax` with `AttachedOneMaxHyp` discharged. -/
theorem no_dim_two_of_AB
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    (H3 : ∀ (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ],
      NoThreeOrMoreZeros κ)
    (hA : FinitePatternExclusion PatternA) (hB : FinitePatternExclusion PatternB)
    (hS : InfiniteStarExclusion) (hF : InfiniteFourAdjExclusion) :
    ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Set.Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Set.Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 2 → False :=
  no_dim_two_of_oneMax hno1 H3 hA hB attachedOneMaxHyp hS hF

end DimTwoClosure
end Saari.EqualMass
