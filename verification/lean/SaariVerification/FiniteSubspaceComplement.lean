import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import SaariVerification.OpenPathPolygonalApproximation

namespace SaariVerification

open Set unitInterval
open scoped Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dense_compl_submodule (S : Submodule ℝ E) (hS : S ≠ ⊤) : Dense (S : Set E)ᶜ := by
  haveI : Filter.NeBot (nhdsWithin (0 : ℝ) {x | IsUnit x}) := by
    simpa only [isUnit_iff_ne_zero] using (inferInstance : Filter.NeBot (nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)))
  rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
  exact fun h => hS (S.eq_top_of_nonempty_interior' h)

/-- The complement of a finite union of proper linear subspaces is dense. -/
theorem dense_compl_iUnion_submodule [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S : ι → Submodule ℝ E) (hS : ∀ i, S i ≠ ⊤) : Dense (⋃ i, (S i : Set E))ᶜ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [compl_iUnion]
  exact dense_iInter_of_isOpen (fun i => (S i).closed_of_finiteDimensional.isOpen_compl)
    (fun i => dense_compl_submodule _ (hS i))

private theorem segment_subset_compl_submodule_of_apex {S L : Submodule ℝ E} {x apex : E}
    (hxL : x ∈ L) (hx : x ∉ S) (hApex : apex ∉ S ⊔ L) : [x -[ℝ] apex] ⊆ (S : Set E)ᶜ := by
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩ hz
  by_cases ht₀ : t = 0
  · exact hx (by simpa only [ht₀, sub_zero, one_smul, zero_smul, add_zero] using hz)
  · apply hApex
    have h₁ : (1 - t) • x + t • apex ∈ S ⊔ L := (le_sup_left : S ≤ S ⊔ L) hz
    have h₂ : (1 - t) • x ∈ S ⊔ L := (S ⊔ L).smul_mem _ ((le_sup_right : L ≤ S ⊔ L) hxL)
    have h := (S ⊔ L).sub_mem h₁ h₂
    rw [add_sub_cancel_left] at h
    have h' := (S ⊔ L).smul_mem t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht₀, one_smul] at h'

private theorem finrank_sup_lt_of_add_finrank_lt [FiniteDimensional ℝ E]
    (S L : Submodule ℝ E) (h : Module.finrank ℝ S + Module.finrank ℝ L < Module.finrank ℝ E) :
    S ⊔ L ≠ ⊤ := by
  intro hTop
  have hRank := S.finrank_sup_add_finrank_inf_eq L
  rw [hTop, finrank_top] at hRank
  omega

/-- A finite collection of paths lying in linear subspaces of small
dimension admits a common apex whose straight cones avoid a given
finite family of subspaces. -/
theorem exists_apex_avoiding_subspaces [FiniteDimensional ℝ E] {ι κ : Type*} [Finite ι] [Finite κ]
    (S : ι → Submodule ℝ E) (L : κ → Submodule ℝ E)
    (hDim : ∀ i j, Module.finrank ℝ (S i) + Module.finrank ℝ (L j) < Module.finrank ℝ E) :
    ∃ a : E, ∀ j x, x ∈ L j → (∀ i, x ∉ S i) → [x -[ℝ] a] ⊆ (⋃ i, (S i : Set E))ᶜ := by
  let T (ij : ι × κ) := S ij.1 ⊔ L ij.2
  have hT (ij : ι × κ) : T ij ≠ ⊤ := finrank_sup_lt_of_add_finrank_lt _ _ (hDim ij.1 ij.2)
  obtain ⟨a, ha⟩ := (dense_compl_iUnion_submodule T hT).nonempty
  refine ⟨a, fun j x hxL hx z hz hzu => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzu
  exact segment_subset_compl_submodule_of_apex hxL (hx i) (fun ha' => ha (mem_iUnion.mpr ⟨(i, j), ha'⟩)) hz hi

/-- A finite family of linear subspaces of codimension at least two
has path-connected complement. -/
theorem isPathConnected_compl_iUnion_submodule [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S : ι → Submodule ℝ E) (hDim : ∀ i, Module.finrank ℝ (S i) + 1 < Module.finrank ℝ E) :
    IsPathConnected (⋃ i, (S i : Set E))ᶜ := by
  let U := (⋃ i, (S i : Set E))ᶜ
  have hS (i : ι) : S i ≠ ⊤ := by
    intro he
    have h := hDim i
    rw [he, finrank_top] at h
    omega
  obtain ⟨x, hx⟩ := (dense_compl_iUnion_submodule S hS).nonempty
  refine ⟨x, hx, ?_⟩
  intro y hy
  let L (b : Bool) := Submodule.span ℝ ({if b then x else y} : Set E)
  have hL (b : Bool) : Module.finrank ℝ (L b) ≤ 1 := by
    simpa only [L, toFinset_singleton, Finset.card_singleton] using
      (finrank_span_le_card (R := ℝ) ({if b then x else y} : Set E))
  obtain ⟨a, ha⟩ := exists_apex_avoiding_subspaces S L
    (fun i j => (Nat.add_le_add_left (hL j) _).trans_lt (hDim i))
  have hxSeg : [x -[ℝ] a] ⊆ U := ha true x (Submodule.subset_span (by simp))
    (fun i hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  have hySeg : [y -[ℝ] a] ⊆ U := ha false y (Submodule.subset_span (by simp))
    (fun i hi => hy (mem_iUnion.mpr ⟨i, hi⟩))
  have hJoined {u v : E} (hSeg : [u -[ℝ] v] ⊆ U) : JoinedIn U u v := by
    have hPath := (convex_segment (𝕜 := ℝ) u v).isPathConnected ⟨u, left_mem_segment ℝ u v⟩
    exact (hPath.joinedIn u (left_mem_segment ℝ u v) v (right_mem_segment ℝ u v)).mono hSeg
  exact (hJoined hxSeg).trans (hJoined hySeg).symm

private noncomputable def squareThreeEdges : Path ((0, 0) : I × I) (0, 1) :=
  (path01.prod (Path.refl 0)).trans
    (((Path.refl 1).prod path01).trans (path01.symm.prod (Path.refl 1)))

private theorem squareThreeEdges_mem_boundary (w : I) :
    (squareThreeEdges w).1 = 1 ∨ (squareThreeEdges w).2 = 0 ∨ (squareThreeEdges w).2 = 1 := by
  unfold squareThreeEdges
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · rw [Path.trans_apply]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

private theorem paths_homotopic_of_shared_apex {U : Set E} {x y : U} (p q : Path x y) (a : E)
    (hp : ∀ w : I, [(p w).val -[ℝ] a] ⊆ U) (hq : ∀ w : I, [(q w).val -[ℝ] a] ⊆ U) :
    p.Homotopic q := by
  let F (r : Path x y) (hr : ∀ w : I, [(r w).val -[ℝ] a] ⊆ U) : C(I × I, U) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) • (r z.2).val + (z.1 : ℝ) • a,
       hr z.2 (by rw [segment_eq_image]; exact ⟨(z.1 : ℝ), z.1.property, rfl⟩)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have h₀ (r : Path x y) (hr) : F r hr (0, 0) = x := by
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • (r 0).val + ((0 : I) : ℝ) • a = x.val
    simp
  have h₁ (r : Path x y) (hr) : F r hr (0, 1) = y := by
    apply Subtype.ext
    change (1 - ((0 : I) : ℝ)) • (r 1).val + ((0 : I) : ℝ) • a = y.val
    simp
  let bottom : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod path01
  let edgePath (r : Path x y) (hr) : Path x y :=
    (squareThreeEdges.map (F r hr).continuous).cast (h₀ r hr).symm (h₁ r hr).symm
  have hEdge (r : Path x y) (hr) : r.Homotopic (edgePath r hr) := by
    obtain ⟨H⟩ := (unitSquare_paths_homotopic bottom squareThreeEdges).map (F r hr)
    let mapped : Path x y := (bottom.map (F r hr).continuous).cast (h₀ r hr).symm (h₁ r hr).symm
    have hm : mapped = r := by
      ext w
      change (1 - ((0 : I) : ℝ)) • (r w).val + ((0 : I) : ℝ) • a = (r w).val
      simp
    have hHom : Path.Homotopy mapped (edgePath r hr) := H
    rw [hm] at hHom
    exact ⟨hHom⟩
  have hSame : edgePath p hp = edgePath q hq := by
    ext w
    change (F p hp (squareThreeEdges w)).val = (F q hq (squareThreeEdges w)).val
    obtain h | h | h := squareThreeEdges_mem_boundary w
    · simp [F, h]
    · simp [F, h]
    · simp [F, h]
  exact (hEdge p hp).trans (hSame.symm ▸ (hEdge q hq).symm)

/-- The complement of finitely many linear subspaces of real codimension
at least three is simply connected. -/
theorem simplyConnectedSpace_compl_iUnion_submodule [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    (S : ι → Submodule ℝ E) (hDim : ∀ i, Module.finrank ℝ (S i) + 2 < Module.finrank ℝ E) :
    SimplyConnectedSpace (↥((⋃ i, (S i : Set E))ᶜ)) := by
  classical
  let U := (⋃ i, (S i : Set E))ᶜ
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_iUnion_submodule S (fun i => (by omega : Module.finrank ℝ (S i) + 1 ≤
      Module.finrank ℝ (S i) + 2).trans_lt (hDim i)))
  have hOpen : IsOpen U := (isClosed_iUnion_of_finite (fun i => (S i).closed_of_finiteDimensional)).isOpen_compl
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨p', hp, L₁, hD₁, hM₁⟩ := path_homotopic_finite_span_path hOpen p
  obtain ⟨q', hq, L₂, hD₂, hM₂⟩ := path_homotopic_finite_span_path hOpen q
  let L := L₁ ∪ L₂
  let T (j : L) : Submodule ℝ E := j.val
  have hD (j : L) : Module.finrank ℝ (T j) ≤ 2 :=
    (Finset.mem_union.mp j.property).elim (hD₁ j.val) (hD₂ j.val)
  obtain ⟨a, ha⟩ := exists_apex_avoiding_subspaces S T
    (fun i j => (Nat.add_le_add_left (hD j) _).trans_lt (hDim i))
  have hp' (w : I) : [(p' w).val -[ℝ] a] ⊆ U := by
    obtain ⟨j, hj, he⟩ := hM₁ w
    exact ha ⟨j, Finset.mem_union_left _ hj⟩ _ he (fun i hi => (p' w).property (mem_iUnion.mpr ⟨i, hi⟩))
  have hq' (w : I) : [(q' w).val -[ℝ] a] ⊆ U := by
    obtain ⟨j, hj, he⟩ := hM₂ w
    exact ha ⟨j, Finset.mem_union_right _ hj⟩ _ he (fun i hi => (q' w).property (mem_iUnion.mpr ⟨i, hi⟩))
  exact hp.trans ((paths_homotopic_of_shared_apex p' q' a hp' hq').trans hq.symm)

/-- Removing the unit-sphere intersections of finitely many linear
subspaces of ambient codimension at least three leaves a simply
connected subspace of the sphere. -/
theorem simplyConnectedSpace_sphere_diff_iUnion_submodule [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] [Nonempty ι] (S : ι → Submodule ℝ E)
    (hDim : ∀ i, Module.finrank ℝ (S i) + 2 < Module.finrank ℝ E) :
    SimplyConnectedSpace (↥(Metric.sphere (0 : E) 1 \ ⋃ i, (S i : Set E))) := by
  let U := (⋃ i, (S i : Set E))ᶜ
  let V := Metric.sphere (0 : E) 1 \ ⋃ i, (S i : Set E)
  letI : SimplyConnectedSpace U := simplyConnectedSpace_compl_iUnion_submodule S hDim
  have hNonzero (z : U) : z.val ≠ 0 := by
    intro he
    let i : ι := Classical.choice inferInstance
    exact z.property (mem_iUnion.mpr ⟨i, he.symm ▸ (S i).zero_mem⟩)
  let radial (z : U) : E := ‖z.val‖⁻¹ • z.val
  have hRadial (z : U) : radial z ∈ V := by
    have hn := norm_pos_iff.mpr (hNonzero z)
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      have h := (S i).smul_mem ‖z.val‖ hi
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h
      exact z.property (mem_iUnion.mpr ⟨i, h⟩)
  let r : C(U, V) := ⟨fun z => ⟨radial z, hRadial z⟩,
    ((continuous_subtype_val.norm.inv₀ (fun z : U => norm_ne_zero_iff.mpr (hNonzero z))).smul
      continuous_subtype_val).subtype_mk hRadial⟩
  let inc : C(V, U) := ⟨fun z => ⟨z.val, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hId (z : V) : r (inc z) = z := by
    apply Subtype.ext
    change ‖z.val‖⁻¹ • z.val = z.val
    rw [mem_sphere_zero_iff_norm.mp z.property.1, inv_one, one_smul]
  have hSurj : Function.Surjective r := fun z => ⟨inc z, hId z⟩
  letI : PathConnectedSpace V := hSurj.pathConnectedSpace r.continuous
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic (p.map inc.continuous) (q.map inc.continuous)).map r
  let p' := ((p.map inc.continuous).map r.continuous).cast (hId x).symm (hId y).symm
  let q' := ((q.map inc.continuous).map r.continuous).cast (hId x).symm (hId y).symm
  have hp : p' = p := by ext w; exact congrArg Subtype.val (hId (p w))
  have hq : q' = q := by ext w; exact congrArg Subtype.val (hId (q w))
  have hH : Path.Homotopy p' q' := H
  rw [hp, hq] at hH
  exact ⟨hH⟩

end SaariVerification
