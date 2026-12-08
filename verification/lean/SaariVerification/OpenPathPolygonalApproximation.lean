import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace SaariVerification

open Set Metric unitInterval
open scoped Convex

private noncomputable def intervalBlend (s t w : I) : I :=
  ⟨(1 - (w : ℝ)) * (s : ℝ) + (w : ℝ) * (t : ℝ), by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr w.property.2) s.property.1)
      (mul_nonneg w.property.1 t.property.1), ?_⟩
    have hs := mul_le_mul_of_nonneg_left s.property.2 (sub_nonneg.mpr w.property.2)
    have ht := mul_le_mul_of_nonneg_left t.property.2 w.property.1
    linarith only [hs, ht]⟩

private theorem intervalBlend_mem_Icc {s t : I} (hst : s ≤ t) (w : I) :
    intervalBlend s t w ∈ Icc s t := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  have h₁ := mul_le_mul_of_nonneg_left hst' w.property.1
  have h₂ := mul_le_mul_of_nonneg_left hst' (sub_nonneg.mpr w.property.2)
  change (s : ℝ) ≤ (intervalBlend s t w : ℝ) ∧ (intervalBlend s t w : ℝ) ≤ (t : ℝ)
  constructor <;> dsimp only [intervalBlend] <;> nlinarith only [h₁, h₂]

private theorem continuous_intervalBlend_joint : Continuous (fun p : I × I × I => intervalBlend p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem continuous_intervalBlend (s t : I) : Continuous (intervalBlend s t) :=
  continuous_intervalBlend_joint.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- Paths with common endpoints in the unit square are homotopic by
interpolating each coordinate. -/
theorem unitSquare_paths_homotopic {x y : I × I} (p q : Path x y) : p.Homotopic q := by
  let H (z : I × I) := (intervalBlend (p z.2).1 (q z.2).1 z.1,
    intervalBlend (p z.2).2 (q z.2).2 z.1)
  have hC : Continuous H := by
    have hLeft : Continuous (fun z : I × I => ((p z.2).1, (q z.2).1, z.1)) := by fun_prop
    have hRight : Continuous (fun z : I × I => ((p z.2).2, (q z.2).2, z.1)) := by fun_prop
    exact (continuous_intervalBlend_joint.comp hLeft).prodMk (continuous_intervalBlend_joint.comp hRight)
  refine ⟨{ toFun := H, continuous_toFun := hC, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro t
    exact Prod.ext (Subtype.ext (by simp [H, intervalBlend])) (Subtype.ext (by simp [H, intervalBlend]))
  · intro t
    exact Prod.ext (Subtype.ext (by simp [H, intervalBlend])) (Subtype.ext (by simp [H, intervalBlend]))
  · intro t s hs
    rcases hs with hs | hs
    · change s = 0 at hs
      subst s
      change H (t, 0) = p 0
      simp only [H, Path.source]
      exact Prod.ext (Subtype.ext (by dsimp [intervalBlend]; ring)) (Subtype.ext (by dsimp [intervalBlend]; ring))
    · change s = 1 at hs
      subst s
      change H (t, 1) = p 1
      simp only [H, Path.target]
      exact Prod.ext (Subtype.ext (by dsimp [intervalBlend]; ring)) (Subtype.ext (by dsimp [intervalBlend]; ring))

private noncomputable def intervalPath {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : I) : Path (p s) (p t) where
  toFun w := p (intervalBlend s t w)
  continuous_toFun := p.continuous.comp (continuous_intervalBlend s t)
  source' := by congr 1; apply Subtype.ext; simp [intervalBlend]
  target' := by congr 1; apply Subtype.ext; simp [intervalBlend]

private lemma intervalPath_apply {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t w : I) : intervalPath p s t w = p (intervalBlend s t w) := rfl

private lemma intervalPath_trans_midpoint {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (s t : I) :
    let m := intervalBlend s t ⟨1 / 2, by norm_num⟩
    (intervalPath p s m).trans (intervalPath p m t) = intervalPath p s t := by
  intro m
  ext w
  rw [Path.trans_apply]
  split_ifs <;> simp only [intervalPath_apply] <;> congr 1 <;> apply Subtype.ext <;>
    dsimp only [intervalBlend, m] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def lineInOpenSet {U : Set E} {x y : U}
    (h : [x.val -[ℝ] y.val] ⊆ U) : Path x y where
  toFun w := ⟨(1 - (w : ℝ)) • x.val + (w : ℝ) • y.val,
    h (by rw [segment_eq_image]; exact ⟨(w : ℝ), w.property, rfl⟩)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem lineInOpenSet_mem_span {U : Set E} {x y : U} (h : [x.val -[ℝ] y.val] ⊆ U)
    (t : I) : (lineInOpenSet h t).val ∈ Submodule.span ℝ ({x.val, y.val} : Set E) := by
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private theorem homotopic_lineInConvex {U K : Set E} {x y : U} (p : Path x y)
    (hK : Convex ℝ K) (hSub : K ⊆ U) (hp : ∀ w, (p w).val ∈ K) :
    p.Homotopic (lineInOpenSet (x := x) (y := y) (hK.segment_subset
      (p.source ▸ hp 0) (p.target ▸ hp 1) |>.trans hSub)) := by
  let hSeg := hK.segment_subset (p.source ▸ hp 0) (p.target ▸ hp 1)
  let q := lineInOpenSet (x := x) (y := y) (hSeg.trans hSub)
  have hq (w : I) : (q w).val ∈ K := hSeg (by
    rw [segment_eq_image]
    exact ⟨(w : ℝ), w.property, rfl⟩)
  let H (z : I × I) : E := (1 - (z.1 : ℝ)) • (p z.2).val + (z.1 : ℝ) • (q z.2).val
  have hH (z : I × I) : H z ∈ U := hSub (hK.segment_subset (hp z.2) (hq z.2) (by
    rw [segment_eq_image]
    exact ⟨(z.1 : ℝ), z.1.property, rfl⟩))
  refine ⟨{ toFun := fun z => ⟨H z, hH z⟩
            continuous_toFun := Continuous.subtype_mk (by unfold H; fun_prop) _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro w
    apply Subtype.ext
    simp [H, q]
  · intro w
    apply Subtype.ext
    simp [H, q]
  · intro w t ht
    apply Subtype.ext
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      simp [H, ← add_smul]
    · change t = 1 at ht
      subst t
      simp [H, ← add_smul]

private theorem finrank_span_pair_le (x y : E) : Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset E)
  have hCard : ({x, y} : Finset E).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h' := h.trans hCard
  have hCoe : (({x, y} : Finset E) : Set E) = {x, y} := by simp
  rw [hCoe] at h'
  exact h'

/-- A path in an open set of a real normed space is homotopic, relative
to its endpoints, to a path contained in finitely many linear subspaces
of dimension at most two. -/
theorem path_homotopic_finite_span_path {U : Set E} (hU : IsOpen U) {x y : U} (p : Path x y) :
    ∃ q : Path x y, p.Homotopic q ∧ ∃ L : Finset (Submodule ℝ E),
      (∀ S ∈ L, Module.finrank ℝ S ≤ 2) ∧ (∀ w : I, ∃ S ∈ L, (q w).val ∈ S) := by
  classical
  let f (w : I) := (p w).val
  have hF : Continuous f := continuous_subtype_val.comp p.continuous
  have hFU : range f ⊆ U := (range_subset_iff.mpr fun w => (p w).property)
  obtain ⟨δ, hδ, hBall⟩ := (isCompact_range hF).exists_thickening_subset_open hU hFU
  have hB (s : I) : ball (f s) δ ⊆ U := (ball_subset_thickening (mem_range_self s) δ).trans hBall
  obtain ⟨ε, hε, hNear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) δ hδ
  have hApprox (n : ℕ) (s t : I) (hst : s ≤ t) (hLen : (t : ℝ) - (s : ℝ) < 2 ^ n * ε) :
      ∃ q : Path (p s) (p t), (intervalPath p s t).Homotopic q ∧ ∃ L : Finset (Submodule ℝ E),
        (∀ S ∈ L, Module.finrank ℝ S ≤ 2) ∧ (∀ w : I, ∃ S ∈ L, (q w).val ∈ S) := by
    induction n generalizing s t with
    | zero =>
      have hIn (w : I) : (intervalPath p s t w).val ∈ ball (f s) δ := by
        have hMem := intervalBlend_mem_Icc hst w
        change (s : ℝ) ≤ (intervalBlend s t w : ℝ) ∧ (intervalBlend s t w : ℝ) ≤ (t : ℝ) at hMem
        change dist (f (intervalBlend s t w)) (f s) < δ
        apply hNear
        change dist (intervalBlend s t w : ℝ) (s : ℝ) < ε
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hMem.1)]
        simp only [pow_zero, one_mul] at hLen
        linarith only [hMem.2, hLen]
      let hConvex := convex_ball (f s) δ
      let hSeg := hConvex.segment_subset ((intervalPath p s t).source ▸ hIn 0)
        ((intervalPath p s t).target ▸ hIn 1)
      let q := lineInOpenSet (hSeg.trans (hB s))
      let S := Submodule.span ℝ ({(p s).val, (p t).val} : Set E)
      refine ⟨q, homotopic_lineInConvex _ hConvex (hB s) hIn, {S}, ?_, ?_⟩
      · intro T hT
        rw [Finset.mem_singleton.mp hT]
        exact finrank_span_pair_le _ _
      · intro w
        exact ⟨S, Finset.mem_singleton_self S, lineInOpenSet_mem_span _ w⟩
    | succ n ih =>
      let m := intervalBlend s t ⟨1 / 2, by norm_num⟩
      have hm := intervalBlend_mem_Icc hst (⟨1 / 2, by norm_num⟩ : I)
      have hLeft : (m : ℝ) - (s : ℝ) < 2 ^ n * ε := by
        dsimp only [m, intervalBlend]
        rw [pow_succ] at hLen
        linarith only [hLen]
      have hRight : (t : ℝ) - (m : ℝ) < 2 ^ n * ε := by
        dsimp only [m, intervalBlend]
        rw [pow_succ] at hLen
        linarith only [hLen]
      obtain ⟨p₁, hp₁, L₁, hDim₁, hMem₁⟩ := ih s m hm.1 hLeft
      obtain ⟨p₂, hp₂, L₂, hDim₂, hMem₂⟩ := ih m t hm.2 hRight
      have hHom := hp₁.hcomp hp₂
      have hSplit : (intervalPath p s m).trans (intervalPath p m t) = intervalPath p s t :=
        intervalPath_trans_midpoint p s t
      rw [hSplit] at hHom
      refine ⟨p₁.trans p₂, hHom, L₁ ∪ L₂, ?_, ?_⟩
      · intro T hT
        exact (Finset.mem_union.mp hT).elim (hDim₁ T) (hDim₂ T)
      · intro w
        rw [Path.trans_apply]
        split_ifs
        · obtain ⟨T, hT, hw⟩ := hMem₁ _
          exact ⟨T, Finset.mem_union_left _ hT, hw⟩
        · obtain ⟨T, hT, hw⟩ := hMem₂ _
          exact ⟨T, Finset.mem_union_right _ hT, hw⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  have hLen : (1 : ℝ) - 0 < 2 ^ n * ε := by simpa using (div_lt_iff₀ hε).mp hn
  obtain ⟨q, hq, L, hDim, hMem⟩ := hApprox n 0 1 (by norm_num) hLen
  have hId : (intervalPath p 0 1).cast p.source.symm p.target.symm = p := by
    ext w
    change (p (intervalBlend 0 1 w)).val = (p w).val
    rw [show intervalBlend 0 1 w = w from Subtype.ext (by simp [intervalBlend])]
  obtain ⟨H⟩ := hq
  have hCast : Path.Homotopy ((intervalPath p 0 1).cast p.source.symm p.target.symm)
      (q.cast p.source.symm p.target.symm) := H
  rw [hId] at hCast
  exact ⟨q.cast p.source.symm p.target.symm, ⟨hCast⟩, L, hDim, hMem⟩

end SaariVerification
