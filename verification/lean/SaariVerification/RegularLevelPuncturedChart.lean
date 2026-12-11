import SaariVerification.BilinearRegularLevelChart
import Mathlib.LinearAlgebra.Dimension.Finite
import SaariVerification.RegularLevelTopology

namespace SaariVerification

open Set Topology Metric
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem preconnected_transverse_puncture (L : W →L[ℝ] ℝ) (hDim : 1 < Module.rank ℝ W)
    {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (ball (0 : ((LinearMap.ker (L : W →ₗ[ℝ] ℝ)) × ℝ) × W) δ \ {q | q.2 = 0}) := by
  let E := (LinearMap.ker (L : W →ₗ[ℝ] ℝ)) × ℝ
  let S : Set (E × W) := ball 0 1 ×ˢ (ball 0 1 \ {0})
  have hS : IsPreconnected S := isPreconnected_prodUnitBalls_remove_subspace (E := E) hDim
  have hEq : (fun q : E × W => δ • q) '' S = ball 0 δ \ {q | q.2 = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      have hN : ‖q‖ < 1 := by
        simp only [Prod.norm_def, max_lt_iff]
        simpa only [mem_ball, dist_zero_right] using
          (show q.1 ∈ ball (0 : E) 1 ∧ q.2 ∈ ball (0 : W) 1 from ⟨hq.1, hq.2.1⟩)
      refine ⟨?_, ?_⟩
      · simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, mul_one] using
          mul_lt_mul_of_pos_left hN hδ
      · change δ • q.2 ≠ 0
        exact smul_ne_zero hδ.ne' hq.2.2
    · intro q hq
      refine ⟨δ⁻¹ • q, ?_, ?_⟩
      · have hN : ‖δ⁻¹ • q‖ < 1 := by
          have hn : ‖q‖ < δ := by simpa only [mem_ball, dist_zero_right] using hq.1
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), inv_mul_cancel₀ hδ.ne']
            using mul_lt_mul_of_pos_left hn (inv_pos.mpr hδ)
        simp only [Prod.norm_def, max_lt_iff] at hN
        exact ⟨by simpa only [mem_ball, dist_zero_right] using hN.1,
          by simpa only [mem_ball, dist_zero_right] using hN.2,
          smul_ne_zero (inv_ne_zero hδ.ne') hq.2⟩
      · change δ • (δ⁻¹ • q) = q
        rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  exact hEq ▸ hS.image _ (continuous_const.smul continuous_id).continuousOn

private theorem origin_in_puncture_closure (L : W →L[ℝ] ℝ) (hDim : 1 < Module.rank ℝ W)
    {δ : ℝ} (hδ : 0 < δ) :
    (0 : ((LinearMap.ker (L : W →ₗ[ℝ] ℝ)) × ℝ) × W) ∈ closure (ball 0 δ \ {q | q.2 = 0}) := by
  have hPos : 0 < Module.rank ℝ W := zero_lt_one.trans hDim
  haveI : Nontrivial W := (rank_pos_iff_nontrivial (R := ℝ)).mp hPos
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min δ ε / (2 * ‖v‖)
  have ht : 0 < t := div_pos (lt_min hδ hε) (by positivity)
  have hSize : t * ‖v‖ = min δ ε / 2 := by dsimp only [t]; field_simp [hNorm.ne']; ring
  have h₁ : t * ‖v‖ < δ := by linarith only [hSize, min_le_left δ ε, hδ]
  have h₂ : t * ‖v‖ < ε := by linarith only [hSize, min_le_right δ ε, hε]
  have hN : 0 ≤ t * ‖v‖ := mul_nonneg ht.le (norm_nonneg _)
  refine ⟨(0, t • v), ⟨?_, smul_ne_zero ht.ne' hv⟩, ?_⟩
  · simpa only [mem_ball, dist_zero_right, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht, max_eq_right hN] using h₁
  · simpa only [dist_zero_left, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht, max_eq_right hN] using h₂

/-- On a regular level in axial coordinates, a transverse-zero point
has a connected open neighborhood whose puncture is connected and
approaches the point. -/
theorem axialRegularLevel_local_puncture {R G : Set (AxialBlocks W)}
    (e : PartialHomeomorph (AxialBlocks W) (AxialBlocks W)) (L : W →L[ℝ] ℝ)
    (hG : IsOpen G) (hBase : (axialBase : AxialBlocks W) ∈ R)
    (hSource : (axialBase : AxialBlocks W) ∈ e.source) (hGood : (axialBase : AxialBlocks W) ∈ G)
    (hE : e axialBase = axialBase) (hDim : 1 < Module.rank ℝ W)
    (hR : ∀ w ∈ e.source ∩ G, w ∈ R ↔ (e w).1.1 = 1 ∧ L (e w).1.2 = 0) :
    ∃ N : Set R, IsOpen N ∧ (⟨axialBase, hBase⟩ : R) ∈ N ∧
      (∀ w ∈ N, w.val ∈ e.source ∩ G) ∧ IsPreconnected N ∧
      IsPreconnected (N \ {w | (e w.val).2.2 = 0}) ∧
      (⟨axialBase, hBase⟩ : R) ∈ closure (N \ {w | (e w.val).2.2 = 0}) := by
  let E := (LinearMap.ker (L : W →ₗ[ℝ] ℝ)) × ℝ
  let fill (q : E × W) : AxialBlocks W := ((1, q.1.1.val), (q.1.2, q.2))
  let free (q : AxialBlocks W) : (W × ℝ) × W := ((q.1.2, q.2.1), q.2.2)
  have hFill : Continuous fill := ((continuous_const.prodMk
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hFree : Continuous free := ((continuous_snd.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hZ : fill 0 = axialBase := by simp [fill, axialBase]
  let V := e.target ∩ e.symm ⁻¹' G
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hG
  have hTarget := e.map_source hSource
  rw [hE] at hTarget
  have hInv0 : e.symm axialBase = axialBase := by
    have h := e.left_inv hSource
    rwa [hE] at h
  have hV0 : fill 0 ∈ V := by
    rw [hZ]
    refine ⟨hTarget, ?_⟩
    change e.symm axialBase ∈ G
    rwa [hInv0]
  obtain ⟨δ, hδ, hSmall⟩ := Metric.isOpen_iff.mp (hFill.isOpen_preimage _ hV) 0 hV0
  let B : Set (E × W) := ball 0 δ
  let B₀ : Set (E × W) := B \ {q | q.2 = 0}
  let N : Set R := Subtype.val ⁻¹' (G ∩ (e.source ∩ e ⁻¹' (free ⁻¹' ball 0 δ)))
  have hOpenN : IsOpen N := continuous_subtype_val.isOpen_preimage _
    (hG.inter (e.isOpen_inter_preimage (hFree.isOpen_preimage _ isOpen_ball)))
  let q₀ : R := ⟨axialBase, hBase⟩
  have hq₀N : q₀ ∈ N := ⟨hGood, hSource, by
    change free (e axialBase) ∈ ball 0 δ
    rw [hE]
    exact mem_ball_self hδ⟩
  have hImageData (q : E × W) (hq : q ∈ B) :
      e.symm (fill q) ∈ R ∧ e.symm (fill q) ∈ e.source ∩ G ∧ e (e.symm (fill q)) = fill q := by
    have h := hSmall hq
    have hSource' : e.symm (fill q) ∈ e.source ∩ G := ⟨e.map_target h.1, h.2⟩
    have hE' := e.right_inv h.1
    refine ⟨(hR _ hSource').mpr ?_, hSource', hE'⟩
    rw [hE']
    exact ⟨rfl, q.1.1.property⟩
  let f (q : E × W) := e.symm (fill q)
  have hfB : ContinuousOn f B := e.symm.continuousOn.comp hFill.continuousOn (fun q hq => (hSmall hq).1)
  have hf0 : f 0 = q₀.val := by rw [show f 0 = e.symm (fill 0) from rfl, hZ, hInv0]
  have hImage : f '' B = Subtype.val '' N := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hR', hS', hE'⟩ := hImageData q hq
      refine ⟨⟨f q, hR'⟩, ⟨hS'.2, hS'.1, ?_⟩, rfl⟩
      change free (e (e.symm (fill q))) ∈ ball 0 δ
      rw [hE']
      simpa only [mem_ball, dist_zero_right, free, fill, Prod.norm_def, Submodule.norm_coe] using (show q ∈ ball 0 δ from hq)
    · rintro _ ⟨z, hz, rfl⟩
      have hzOpen : z.val ∈ e.source ∩ G := ⟨hz.2.1, hz.1⟩
      have hzLevel := (hR z.val hzOpen).mp z.property
      let q : E × W := ((⟨(e z.val).1.2, hzLevel.2⟩, (e z.val).2.1), (e z.val).2.2)
      have hfill : fill q = e z.val := Prod.ext (Prod.ext hzLevel.1.symm rfl) rfl
      refine ⟨q, ?_, ?_⟩
      · have hn : free (e z.val) ∈ ball 0 δ := hz.2.2
        simpa only [B, mem_ball, dist_zero_right, free, q, Prod.norm_def, Submodule.norm_coe] using hn
      · change e.symm (fill q) = z.val
        rw [hfill, e.left_inv hzOpen.1]
  let T : Set R := {w | (e w.val).2.2 = 0}
  have hPuncture : f '' B₀ = Subtype.val '' (N \ T) := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hEq⟩ := hImage.le ⟨q, hq.1, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, hEq⟩
      change (e z.val).2.2 ≠ 0
      rw [hEq, show e (f q) = fill q from (hImageData q hq.1).2.2]
      exact hq.2
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, hq, hEq⟩ := hImage.ge ⟨z, hz.1, rfl⟩
      refine ⟨q, ⟨hq, ?_⟩, hEq⟩
      change q.2 ≠ 0
      have he := (hImageData q hq).2.2
      change e (f q) = fill q at he
      rw [hEq] at he
      exact (congrArg (fun w : AxialBlocks W => w.2.2) he) ▸ hz.2
  have hPre : IsPreconnected N :=
    IsInducing.subtypeVal.isPreconnected_image.mp (hImage ▸ (Metric.isConnected_ball hδ).isPreconnected.image f hfB)
  have hPre₀ : IsPreconnected (N \ T) := IsInducing.subtypeVal.isPreconnected_image.mp
    (hPuncture ▸ (preconnected_transverse_puncture L hDim hδ).image f (hfB.mono diff_subset))
  have hfC : ContinuousAt f 0 :=
    (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hZ.symm ▸ hTarget))).comp hFill.continuousAt
  have hClos : q₀.val ∈ closure (f '' B₀) := by
    rw [← hf0]
    exact hfC.continuousWithinAt.mem_closure_image (origin_in_puncture_closure L hDim hδ)
  refine ⟨N, hOpenN, hq₀N, fun _ h => ⟨h.2.1, h.1⟩, hPre, hPre₀, ?_⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← hPuncture]
  exact hClos

end SaariVerification
