import Saari.EqualMassDimTwo.Closure
import Saari.EqualMassDimTwo.TangentCriticalFinalPath

/-!
# Equal-Mass (`no_dim_two`, D2.7): pattern `D` in closure form (`0 sorry`)

`FinitePatternExclusion PatternD` (the universal per-pattern form consumed by
`DimTwoClosure.no_dim_two_of_split`) from the single NAMED open statement `PathAlgSupply`: the two
algebraicity clauses `halgCrit`, `halgLog` of `TangentInertialModel.path_false_closed`
(TeX Sections 4.14-4.15) for the relabelled / swapped models.

* `exists_path_canonical`: every instance of `PatternD` is, after possibly exchanging the circular
  components (`swap`) and relabelling the bodies, in the canonical labelling of `path_false`;
* `TangentInertialModel.hD`: the abstract exclusion, from `T.VarZ` and the algebraicity clauses;
* `DimTwoClosure.PathAlgSupply`, `DimTwoClosure.finitePatternExclusion_D`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Bodies realising pattern D: end edges `{i,j}`, `{k,l}` in the mask `cP`, middle edge `{i,k}` in
the mask `cM`. -/
lemma exists_path_labels : ∀ cP cM : Fin 64, maskCount (maskOfCode cP) = 2 →
    IsTransMask (maskOfCode cP) → maskCount (maskOfCode cM) = 1 →
    (∀ e, maskOfCode cM e = true → maskOfCode cP e = false) →
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      (maskOfCode cP (edgeOfPair i j) = true ∧ maskOfCode cP (edgeOfPair i k) = false ∧
        maskOfCode cP (edgeOfPair i l) = false ∧ maskOfCode cP (edgeOfPair j k) = false ∧
        maskOfCode cP (edgeOfPair j l) = false ∧ maskOfCode cP (edgeOfPair k l) = true) ∧
      (maskOfCode cM (edgeOfPair i j) = false ∧ maskOfCode cM (edgeOfPair i k) = true ∧
        maskOfCode cM (edgeOfPair i l) = false ∧ maskOfCode cM (edgeOfPair j k) = false ∧
        maskOfCode cM (edgeOfPair j l) = false ∧ maskOfCode cM (edgeOfPair k l) = false) := by
  decide +kernel

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- The algebraicity clause `halgCrit` of `path_false` (all three orders equal, `2m = 5s`). -/
def PathAlgCrit : Prop :=
  ∀ s : ℕ, 0 < s →
    (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
    (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
    (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ))

/-- The algebraicity clause `halgLog` of `path_false` (ends maximal, `2m = 2t + 3s`). -/
def PathAlgLog : Prop :=
  ∀ s t : ℕ, 0 < t → t < s →
    (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
    (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
    (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
    IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
      ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ))

omit [CharZero C] in
/-- **Canonical labelling of pattern D, first disjunct** (ends in the plus mask, middle edge in the
minus mask): after a permutation of the bodies the masks are exactly those of `path_false`. -/
theorem exists_path_relabel [DecidableEq F]
    (h : maskCount (eqMask T.Pc) = 2 ∧ IsTransMask (eqMask T.Pc) ∧ maskCount (eqMask T.Mc) = 1 ∧
      ∀ e, eqMask T.Mc e = true → eqMask T.Pc e = false) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, eqMask (T.relabel σ).Pc e = true ↔ (e = 0 ∨ e = 5)) ∧
      (∀ e : Fin 6, eqMask (T.relabel σ).Mc e = true ↔ e = 1) := by
  obtain ⟨h2, htr, h1, hdis⟩ := h
  have hPm : maskOfCode (codeOfMask (eqMask T.Pc)) = eqMask T.Pc :=
    funext (maskOfCode_codeOfMask _)
  have hMm : maskOfCode (codeOfMask (eqMask T.Mc)) = eqMask T.Mc :=
    funext (maskOfCode_codeOfMask _)
  have hl := exists_path_labels (codeOfMask (eqMask T.Pc)) (codeOfMask (eqMask T.Mc))
  rw [hPm, hMm] at hl
  obtain ⟨i, j, k, l, ⟨hij, hik, hil, hjk, hjl, hkl⟩, ⟨p0, p1, p2, p3, p4, p5⟩,
    ⟨m0, m1, m2, m3, m4, m5⟩⟩ := hl h2 htr h1 hdis
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  have em0 : edgeMap σ 0 = edgeOfPair i j := by
    unfold edgeMap; show edgeOfPair (σ 0) (σ 1) = _; rw [s0, s1]
  have em1 : edgeMap σ 1 = edgeOfPair i k := by
    unfold edgeMap; show edgeOfPair (σ 0) (σ 2) = _; rw [s0, s2]
  have em2 : edgeMap σ 2 = edgeOfPair i l := by
    unfold edgeMap; show edgeOfPair (σ 0) (σ 3) = _; rw [s0, s3]
  have em3 : edgeMap σ 3 = edgeOfPair j k := by
    unfold edgeMap; show edgeOfPair (σ 1) (σ 2) = _; rw [s1, s2]
  have em4 : edgeMap σ 4 = edgeOfPair j l := by
    unfold edgeMap; show edgeOfPair (σ 1) (σ 3) = _; rw [s1, s3]
  have em5 : edgeMap σ 5 = edgeOfPair k l := by
    unfold edgeMap; show edgeOfPair (σ 2) (σ 3) = _; rw [s2, s3]
  refine ⟨σ, ?_, ?_⟩
  · intro e
    rw [eqMask_relabel_Pc]
    fin_cases e
    · show eqMask T.Pc (edgeMap σ 0) = true ↔ _
      rw [em0, p0]; simp
    · show eqMask T.Pc (edgeMap σ 1) = true ↔ _
      rw [em1, p1]; decide
    · show eqMask T.Pc (edgeMap σ 2) = true ↔ _
      rw [em2, p2]; decide
    · show eqMask T.Pc (edgeMap σ 3) = true ↔ _
      rw [em3, p3]; decide
    · show eqMask T.Pc (edgeMap σ 4) = true ↔ _
      rw [em4, p4]; decide
    · show eqMask T.Pc (edgeMap σ 5) = true ↔ _
      rw [em5, p5]; simp
  · intro e
    rw [eqMask_relabel_Mc]
    fin_cases e
    · show eqMask T.Mc (edgeMap σ 0) = true ↔ _
      rw [em0, m0]; decide
    · show eqMask T.Mc (edgeMap σ 1) = true ↔ _
      rw [em1, m1]; simp
    · show eqMask T.Mc (edgeMap σ 2) = true ↔ _
      rw [em2, m2]; decide
    · show eqMask T.Mc (edgeMap σ 3) = true ↔ _
      rw [em3, m3]; decide
    · show eqMask T.Mc (edgeMap σ 4) = true ↔ _
      rw [em4, m4]; decide
    · show eqMask T.Mc (edgeMap σ 5) = true ↔ _
      rw [em5, m5]; decide

omit [CharZero C] in
/-- **Canonical labelling of pattern D**: a model with `PatternD (eqMask Pc) (eqMask Mc)` is, after
possibly exchanging the two circular components (`swap`) and relabelling the bodies, in the
canonical labelling of `path_false` (all labellings of the path, both orientations). -/
theorem exists_path_canonical [DecidableEq F] (h : PatternD (eqMask T.Pc) (eqMask T.Mc)) :
    ∃ T' : TangentInertialModel P m,
      (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) ∧
      (∀ e : Fin 6, eqMask T'.Pc e = true ↔ (e = 0 ∨ e = 5)) ∧
      (∀ e : Fin 6, eqMask T'.Mc e = true ↔ e = 1) := by
  rcases h with h | h
  · obtain ⟨σ, hσ⟩ := T.exists_path_relabel h
    exact ⟨T.relabel σ, ⟨σ, Or.inl rfl⟩, hσ⟩
  · obtain ⟨σ, hσ⟩ := T.swap.exists_path_relabel h
    exact ⟨T.swap.relabel σ, ⟨σ, Or.inr rfl⟩, hσ⟩

/-- **Hypothesis `hD` of `no_complementary_pole` (TeX 4.14-4.15)** for an inertial tangential
model: from `T.VarZ` and the two algebraicity clauses for the relabelled / swapped models. -/
theorem hD [IsAlgClosed C] [DecidableEq F] (hvar : T.VarZ)
    (halg : ∀ T' : TangentInertialModel P m,
      (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) →
      T'.PathAlgCrit ∧ T'.PathAlgLog) :
    PatternD (eqMask T.Pc) (eqMask T.Mc) → False := by
  intro hpat
  obtain ⟨T', hT', hPm, hMm⟩ := T.exists_path_canonical hpat
  have hvar' : T'.VarZ := by
    obtain ⟨σ, rfl | rfl⟩ := hT'
    · exact (T.varZ_relabel σ).mpr hvar
    · exact (T.swap.varZ_relabel σ).mpr (T.varZ_swap.mpr hvar)
  obtain ⟨hc, hl⟩ := halg T' hT'
  exact T'.path_false_closed hPm hMm
    (fun h => hvar'.not_const ⟨fun i => (h i).1, fun i => (h i).2⟩) hc hl

end TangentInertialModel

end

end DimTwoTangent

namespace DimTwoClosure

open Finset DimTwoTangent DimTwoGraphs DimTwoDivisor DimTwoCount DimTwoIndep

open scoped Classical in
/-- **The only remaining input for pattern `D`** (TeX 4.14-4.15): in the context of
`FinitePatternExclusion PatternD`, the two algebraicity clauses of `path_false` (the divided
leading coefficients are algebraic over `ℂ(p)`) for every relabelled / swapped model. -/
def PathAlgSupply : Prop :=
  ∀ (M : DimTwoSurfaceModel) (P : DivisorialPlace ℂ M.core.L),
    IsTangential P.O M.core.D → HasDistanceCurve M.core P →
    (∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) →
    ∀ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = DimTwoFlowBox.laurentDeriv ℂ g) → FB.ξ = HahnSeries.single 1 1 →
      OrderClause P FB → 0 ≤ FB.m →
      ∀ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) → T.U = (M.U0 : ℂ) → T.VarZ →
        5 ≤ (univ.image T.Pc).card + (univ.image T.Mc).card →
        PatternD (eqMask T.Pc) (eqMask T.Mc) →
        ∀ T' : TangentInertialModel FB.toFlowCoeff FB.m,
          (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) →
          T'.PathAlgCrit ∧ T'.PathAlgLog

/-- **Pattern `D` (TeX 4.14-4.15)** in closure form, from the named algebraicity supply. -/
theorem finitePatternExclusion_D (halg : PathAlgSupply) : FinitePatternExclusion PatternD := by
  classical
  intro M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 hpat
  exact T.hD hvar (halg M P hX hcurve hfin FB hd hξ hord hm T hT hTU hvar h5 hpat) hpat

end DimTwoClosure
end Saari.EqualMass
