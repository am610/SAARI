import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.NormedSpace.HomeomorphBall
import Mathlib.Topology.Order.LocalExtr

namespace SaariVerification

open Set Topology Filter

/-- A dense subset of a preconnected space is preconnected if each point
has an open neighborhood whose intersection with that subset is preconnected. -/
theorem isPreconnected_of_dense_locally_preconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : Set X} (hDense : Dense S)
    (hLocal : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ S)) :
    IsPreconnected S := by
  classical
  intro u v hu hv hCover hU hV
  by_contra hEmpty
  let extend (A : Set X) := ⋃₀ {W : Set X | IsOpen W ∧ W ∩ S ⊆ A}
  have hOpen (A : Set X) : IsOpen (extend A) := isOpen_sUnion (fun _ hw => hw.1)
  have hSides {W : Set X} (hW : IsPreconnected (W ∩ S)) : W ∩ S ⊆ u ∨ W ∩ S ⊆ v := by
    by_cases hU' : W ∩ S ⊆ u
    · exact Or.inl hU'
    · right
      intro y hy
      by_contra hyv
      obtain ⟨z, hz, hzu⟩ := not_subset.mp hU'
      have hyu : y ∈ u := (hCover hy.2).resolve_right hyv
      have hzv : z ∈ v := (hCover hz.2).resolve_left hzu
      obtain ⟨p, hp, hpu, hpv⟩ := hW u v hu hv (inter_subset_right.trans hCover) ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
      exact hEmpty ⟨p, hp.2, hpu, hpv⟩
  have hExtend : (univ : Set X) ⊆ extend u ∪ extend v := by
    intro x _
    obtain ⟨W, hW, hx, hWConn⟩ := hLocal x
    rcases hSides hWConn with hu' | hv'
    · exact Or.inl (mem_sUnion.mpr ⟨W, ⟨hW, hu'⟩, hx⟩)
    · exact Or.inr (mem_sUnion.mpr ⟨W, ⟨hW, hv'⟩, hx⟩)
  obtain ⟨x, hx, hxu⟩ := hU
  obtain ⟨y, hy, hyv⟩ := hV
  have hxE : x ∈ extend u := by
    obtain ⟨W, hW, hxW, hConn⟩ := hLocal x
    have hu' := (hSides hConn).resolve_right (fun hv' => hEmpty ⟨x, hx, hxu, hv' ⟨hxW, hx⟩⟩)
    exact mem_sUnion.mpr ⟨W, ⟨hW, hu'⟩, hxW⟩
  have hyE : y ∈ extend v := by
    obtain ⟨W, hW, hyW, hConn⟩ := hLocal y
    have hv' := (hSides hConn).resolve_left (fun hu' => hEmpty ⟨y, hy, hu' ⟨hyW, hy⟩, hyv⟩)
    exact mem_sUnion.mpr ⟨W, ⟨hW, hv'⟩, hyW⟩
  obtain ⟨z, _, hzU, hzV⟩ := isPreconnected_univ (extend u) (extend v) (hOpen u) (hOpen v) hExtend
    ⟨x, mem_univ x, hxE⟩ ⟨y, mem_univ y, hyE⟩
  obtain ⟨U, ⟨hOpenU, hUS⟩, hzU'⟩ := mem_sUnion.mp hzU
  obtain ⟨V, ⟨hOpenV, hVS⟩, hzV'⟩ := mem_sUnion.mp hzV
  obtain ⟨p, ⟨hpU, hpV⟩, hpS⟩ := hDense.inter_open_nonempty (U ∩ V) (hOpenU.inter hOpenV) ⟨z, hzU', hzV'⟩
  exact hEmpty ⟨p, hpS, hUS ⟨hpU, hpS⟩, hVS ⟨hpV, hpS⟩⟩

/-- A dense open subset is preconnected if it is locally preconnected
at each point of its closed complement. -/
theorem isPreconnected_of_dense_open_with_local_boundary {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {S : Set X} (hOpenS : IsOpen S) (hDense : Dense S)
    (hLocal : ∀ x ∉ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ S)) :
    IsPreconnected S := by
  classical
  intro u v hu hv hCover hU hV
  by_contra hEmpty
  let extend (A : Set X) := ⋃₀ {W : Set X | IsOpen W ∧ W ∩ S ⊆ A}
  have hOpen (A : Set X) : IsOpen (extend A) := isOpen_sUnion (fun _ hw => hw.1)
  have hInside {A : Set X} (hA : IsOpen A) : A ∩ S ⊆ extend A := by
    intro x hx
    exact mem_sUnion.mpr ⟨A ∩ S, ⟨hA.inter hOpenS, fun _ hm => hm.1.1⟩, hx⟩
  have hSides {W : Set X} (hW : IsPreconnected (W ∩ S)) : W ∩ S ⊆ u ∨ W ∩ S ⊆ v := by
    by_cases hU' : W ∩ S ⊆ u
    · exact Or.inl hU'
    · right
      intro y hy
      by_contra hyv
      obtain ⟨z, hz, hzu⟩ := not_subset.mp hU'
      have hyu : y ∈ u := (hCover hy.2).resolve_right hyv
      have hzv : z ∈ v := (hCover hz.2).resolve_left hzu
      obtain ⟨p, hp, hpu, hpv⟩ := hW u v hu hv (inter_subset_right.trans hCover) ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
      exact hEmpty ⟨p, hp.2, hpu, hpv⟩
  have hExtend : (univ : Set X) ⊆ extend u ∪ extend v := by
    intro x _
    by_cases hx : x ∈ S
    · rcases hCover hx with hxU | hxV
      · exact Or.inl (hInside hu ⟨hxU, hx⟩)
      · exact Or.inr (hInside hv ⟨hxV, hx⟩)
    · obtain ⟨W, hW, hxW, hWConn⟩ := hLocal x hx
      rcases hSides hWConn with hu' | hv'
      · exact Or.inl (mem_sUnion.mpr ⟨W, ⟨hW, hu'⟩, hxW⟩)
      · exact Or.inr (mem_sUnion.mpr ⟨W, ⟨hW, hv'⟩, hxW⟩)
  obtain ⟨x, hx, hxu⟩ := hU
  obtain ⟨y, hy, hyv⟩ := hV
  obtain ⟨z, _, hzU, hzV⟩ := isPreconnected_univ (extend u) (extend v) (hOpen u) (hOpen v) hExtend
    ⟨x, mem_univ x, hInside hu ⟨hxu, hx⟩⟩ ⟨y, mem_univ y, hInside hv ⟨hyv, hy⟩⟩
  obtain ⟨U, ⟨hOpenU, hUS⟩, hzU'⟩ := mem_sUnion.mp hzU
  obtain ⟨V, ⟨hOpenV, hVS⟩, hzV'⟩ := mem_sUnion.mp hzV
  obtain ⟨p, ⟨hpU, hpV⟩, hpS⟩ := hDense.inter_open_nonempty (U ∩ V) (hOpenU.inter hOpenV) ⟨z, hzU', hzV'⟩
  exact hEmpty ⟨p, hpS, hUS ⟨hpU, hpS⟩, hVS ⟨hpV, hpS⟩⟩

/-- The punctured unit ball is path connected in real dimension at least two. -/
theorem isPathConnected_puncturedUnitBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hDim : 1 < Module.rank ℝ F) : IsPathConnected (Metric.ball (0 : F) 1 \ {0}) := by
  let e : F ≃ₜ Metric.ball (0 : F) 1 := Homeomorph.unitBall
  let f (x : F) : F := e x
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hZero : f 0 = 0 := Homeomorph.coe_unitBall_apply_zero
  have hInj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hImage : f '' ({0} : Set F)ᶜ = Metric.ball (0 : F) 1 \ {0} := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(e x).property, ?_⟩
      intro h
      exact hx (hInj ((mem_singleton_iff.mp h).trans hZero.symm))
    · rintro y ⟨hy, hy₀⟩
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      have he : f x = y := congrArg Subtype.val hx
      refine ⟨x, ?_, he⟩
      intro hx₀
      have hEq := mem_singleton_iff.mp hx₀
      apply hy₀
      exact mem_singleton_iff.mpr (he.symm.trans (hEq ▸ hZero))
  rw [← hImage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hDim (0 : F)).image' hf.continuousOn

/-- A product chart remains preconnected after deleting its central
subspace when the transverse real dimension is at least two. -/
theorem isPreconnected_prodUnitBalls_remove_subspace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hDim : 1 < Module.rank ℝ F) :
    IsPreconnected ((Metric.ball (0 : E) 1) ×ˢ (Metric.ball (0 : F) 1 \ {0})) :=
  (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)).isPreconnected.prod
    (isPathConnected_puncturedUnitBall hDim).isConnected.isPreconnected

/-- Deleting a closed subset with product charts of transverse dimension
at least two preserves preconnectedness of a locally connected space. -/
theorem isPreconnected_compl_of_local_product_charts {X E F : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set X} (hB : IsClosed B) (hDense : Dense Bᶜ) (hDim : 1 < Module.rank ℝ F)
    (hChart : ∀ x ∈ B, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ e : W ≃ₜ ((Metric.ball (0 : E) 1) ×ˢ (Metric.ball (0 : F) 1) : Set (E × F)),
        ∀ p : W, p.val ∈ B ↔ (e p).val.2 = 0) : IsPreconnected Bᶜ := by
  classical
  apply isPreconnected_of_dense_locally_preconnected hDense
  intro x
  by_cases hx : x ∈ B
  · obtain ⟨W, hW, hxW, e, hMap⟩ := hChart x hx
    let A : Set (E × F) := (Metric.ball (0 : E) 1) ×ˢ (Metric.ball (0 : F) 1)
    let G : Set A := {q | q.val.2 ≠ 0}
    have hGImage : ((↑) : A → E × F) '' G = (Metric.ball (0 : E) 1) ×ˢ (Metric.ball (0 : F) 1 \ {0}) := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨q.property.1, q.property.2, hq⟩
      · rintro q ⟨hq₁, hq₂, hq₀⟩
        exact ⟨⟨q, hq₁, hq₂⟩, hq₀, rfl⟩
    have hG : IsPreconnected G := IsInducing.subtypeVal.isPreconnected_image.mp
      (hGImage.symm ▸ isPreconnected_prodUnitBalls_remove_subspace (E := E) hDim)
    let f (q : A) : X := (e.symm q).val
    have hF : Continuous f := continuous_subtype_val.comp e.symm.continuous
    have hImage : f '' G = W ∩ Bᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨(e.symm q).property, ?_⟩
        have he := (hMap (e.symm q)).not
        rw [e.apply_symm_apply] at he
        exact he.mpr hq
      · rintro p ⟨hpW, hpB⟩
        exact ⟨e ⟨p, hpW⟩, (hMap ⟨p, hpW⟩).not.mp hpB,
          congrArg Subtype.val (e.symm_apply_apply ⟨p, hpW⟩)⟩
    exact ⟨W, hW, hxW, hImage ▸ (hG.image _ hF.continuousOn)⟩
  · let W := connectedComponentIn Bᶜ x
    have hSub : W ⊆ Bᶜ := connectedComponentIn_subset Bᶜ x
    refine ⟨W, hB.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hx, ?_⟩
    rw [inter_eq_left.mpr hSub]
    exact isPreconnected_connectedComponentIn

private theorem closure_component_inter_eq {X : Type*} [TopologicalSpace X] {U : Set X} {x : X}
    (hx : x ∈ U) : closure (connectedComponentIn U x) ∩ U = connectedComponentIn U x := by
  let C := connectedComponentIn U x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hC : C ⊆ U := connectedComponentIn_subset U x
  have hI : IsPreconnected (closure C ∩ U) := isPreconnected_connectedComponentIn.subset_closure
    (fun z hz => ⟨subset_closure hz, hC hz⟩) inter_subset_left
  exact subset_antisymm (hI.subset_connectedComponentIn ⟨subset_closure hxC, hx⟩ inter_subset_right)
    (fun z hz => ⟨subset_closure hz, hC hz⟩)

/-- A component of the open lower side of a level has preconnected
boundary if the upper side is preconnected and intersections of closed
preconnected covers of the ambient space are preconnected. -/
theorem strictSublevel_component_boundary_preconnected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] (f : X → ℝ) (hf : Continuous f) (a : ℝ)
    (hIntersection : ∀ A B : Set X, IsClosed A → IsClosed B → IsPreconnected A → IsPreconnected B →
      A ∪ B = univ → IsPreconnected (A ∩ B))
    (hUpper : IsConnected {x | a ≤ f x}) (x : X) :
    IsPreconnected (closure (connectedComponentIn {y | f y < a} x) \ connectedComponentIn {y | f y < a} x) := by
  let U := {y | f y < a}
  let V := {y | a ≤ f y}
  let C (x : X) := connectedComponentIn U x
  have hU : IsOpen U := isOpen_lt hf continuous_const
  have hCU (z : X) : C z ⊆ U := connectedComponentIn_subset _ _
  have hCO (z : X) : IsOpen (C z) := hU.connectedComponentIn
  have hCC (z : X) : IsPreconnected (closure (C z)) := isPreconnected_connectedComponentIn.closure
  have hDisj : Disjoint U V := disjoint_left.mpr fun z h₁ h₂ =>
    (not_le_of_gt (show f z < a from h₁)) h₂
  have hMeet (z : X) (hz : z ∈ U) : (closure (C z) ∩ V).Nonempty := by
    by_contra h
    have hCU' : closure (C z) ⊆ U := by
      intro y hy
      change f y < a
      exact lt_of_not_ge (fun hv => h ⟨y, hy, hv⟩)
    have hEq : closure (C z) = C z := (inter_eq_left.mpr hCU').symm.trans (closure_component_inter_eq hz)
    have hc : IsClosed (C z) := hEq ▸ isClosed_closure
    have huniv := (show IsClopen (C z) from ⟨hc, hCO z⟩).eq_univ ⟨z, mem_connectedComponentIn hz⟩
    obtain ⟨v, hv⟩ := hUpper.nonempty
    exact Set.disjoint_left.mp hDisj (hCU z (huniv.symm ▸ mem_univ v)) hv
  have hComp : IsPreconnected (C x)ᶜ := by
    obtain ⟨v, hv⟩ := hUpper.nonempty
    apply isPreconnected_of_forall v
    intro y hy
    have hVC : V ⊆ (C x)ᶜ := fun z hz hzc => (Set.disjoint_left.mp hDisj) (hCU x hzc) hz
    by_cases hyv : y ∈ V
    · exact ⟨V, hVC, hv, hyv, hUpper.isPreconnected⟩
    have hyU : y ∈ U := show f y < a from lt_of_not_ge hyv
    have hClosedSubset : closure (C y) ⊆ (C x)ᶜ := by
      intro z hz hzx
      have hzU : z ∈ U := hCU x hzx
      have hzI : z ∈ closure (connectedComponentIn U y) ∩ U := ⟨hz, hzU⟩
      rw [closure_component_inter_eq hyU] at hzI
      have hzC : z ∈ C y := hzI
      have hEq : C y = C x := (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzx).symm
      exact hy (hEq ▸ mem_connectedComponentIn hyU)
    refine ⟨V ∪ closure (C y), union_subset hVC hClosedSubset, Or.inl hv,
      Or.inr (subset_closure (mem_connectedComponentIn hyU)), ?_⟩
    exact IsPreconnected.union' (by simpa only [inter_comm] using hMeet y hyU) hUpper.isPreconnected (hCC y)
  have hCover : closure (C x) ∪ (C x)ᶜ = univ := by
    ext z
    by_cases hz : z ∈ C x
    · simp [subset_closure hz]
    · simp [hz]
  change IsPreconnected (closure (C x) ∩ (C x)ᶜ)
  exact hIntersection _ _ isClosed_closure (hCO x).isClosed_compl (hCC x) hComp hCover

/-- A continuous curve approaching a level from below lies in one
component of the strict sublevel, whose closure contains the endpoint. -/
theorem mem_closure_strictSublevel_component_of_curve {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (a : ℝ) (γ : ℝ → X) (hγ : Continuous γ) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t ∈ Ioo (-δ) 0, f (γ t) < a) :
    ∃ x, f x < a ∧ γ 0 ∈ closure (connectedComponentIn {y | f y < a} x) := by
  let U := {y | f y < a}
  let J := Ioo (-δ) 0
  have hδ' : -δ < 0 := neg_lt_zero.mpr hδ
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr hδ'
  have hP : IsPreconnected (γ '' J) := isPreconnected_Ioo.image γ hγ.continuousOn
  have hSub : γ '' J ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hLower t ht
  have hC := hP.subset_connectedComponentIn ⟨t₀, ht₀, rfl⟩ hSub
  refine ⟨γ t₀, hLower t₀ ht₀, closure_mono hC (image_closure_subset_closure_image hγ ?_)⟩
  refine ⟨0, ?_, rfl⟩
  change 0 ∈ closure (Ioo (-δ) 0)
  rw [closure_Ioo hδ'.ne]
  exact ⟨hδ'.le, le_rfl⟩

/-- If the level contains no local maximum, the weak superlevel is
the closure of the strict superlevel. -/
theorem closure_strictSuperlevel_eq {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hf : Continuous f) (a : ℝ) (hMax : ∀ p, f p = a → ¬IsLocalMax f p) :
    closure {x | a < f x} = {x | a ≤ f x} := by
  apply subset_antisymm
  · exact closure_minimal (fun x hx => (show a < f x from hx).le) (isClosed_le continuous_const hf)
  · intro p hp
    change a ≤ f p at hp
    rcases hp.lt_or_eq with hp | hp
    · exact subset_closure hp
    · rw [mem_closure_iff_frequently]
      intro h
      apply hMax p hp.symm
      exact h.mono (fun q hq => (le_of_not_gt hq).trans_eq hp)

/-- Component transitivity below a level transfers to its connected
boundaries when every level point is approached from one component. -/
theorem level_components_transitive_of_strictSublevel {X G : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (a : ℝ) (e : G → X ≃ₜ X) (hInv : ∀ g x, f (e g x) = f x)
    (hBoundary : ∀ x, f x < a → IsPreconnected
      (closure (connectedComponentIn {z | f z < a} x) \ connectedComponentIn {z | f z < a} x))
    (hApproach : ∀ p, f p = a → ∃ x, f x < a ∧ p ∈ closure (connectedComponentIn {z | f z < a} x))
    (hAction : ∀ x y, f x < a → f y < a → ∃ g, e g x ∈ connectedComponentIn {z | f z < a} y)
    {p q : X} (hp : f p = a) (hq : f q = a) :
    ∃ g, ∃ S ⊆ {w | f w = a}, IsPreconnected S ∧ e g p ∈ S ∧ q ∈ S := by
  let U := {z | f z < a}
  let C (x : X) := connectedComponentIn U x
  obtain ⟨x, hx, hpC⟩ := hApproach p hp
  obtain ⟨y, hy, hqC⟩ := hApproach q hq
  obtain ⟨g, hg⟩ := hAction x y hx hy
  have hMap : MapsTo (e g) U U := by intro z hz; change f (e g z) < a; rwa [hInv]
  have hImage : e g '' C x ⊆ C y := by
    have hP : IsPreconnected (e g '' C x) := isPreconnected_connectedComponentIn.image _ (e g).continuous.continuousOn
    have h := hP.subset_connectedComponentIn (mem_image_of_mem (e g) (mem_connectedComponentIn (show x ∈ U from hx)))
      (fun w ⟨z, hz, he⟩ => he ▸ hMap (connectedComponentIn_subset U x hz))
    rw [← connectedComponentIn_eq (show (e g) x ∈ connectedComponentIn U y from hg)] at h
    exact h
  have hLower : ∀ z ∈ C y, f z < a := connectedComponentIn_subset U y
  have hClosure : closure (C y) ⊆ {z | f z ≤ a} :=
    closure_minimal (fun z hz => (hLower z hz).le) (isClosed_le hf continuous_const)
  refine ⟨g, closure (C y) \ C y, ?_, hBoundary y hy, ?_, ⟨hqC, fun h => (hLower q h).ne hq⟩⟩
  · intro z hz
    refine le_antisymm (hClosure hz.1) (le_of_not_gt ?_)
    intro hzU
    apply hz.2
    have h : z ∈ closure (connectedComponentIn U y) ∩ U := ⟨hz.1, hzU⟩
    rwa [closure_component_inter_eq (show y ∈ U from hy)] at h
  · refine ⟨closure_mono hImage (image_closure_subset_closure_image (e g).continuous ⟨p, hpC, rfl⟩), ?_⟩
    intro h
    exact (hLower _ h).ne ((hInv g p).trans hp)

end SaariVerification
