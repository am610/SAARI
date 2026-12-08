import SaariVerification.RegularLevelTopology

namespace SaariVerification

open Set Topology

/-- If the deleted locus has connected open neighborhoods with
connected punctures, removing it preserves preconnectedness within
each original connected component. -/
theorem connectedComponent_diff_preconnected {X : Type*} [TopologicalSpace X]
    {B : Set X} (hB : IsClosed B)
    (hChart : ∀ x ∈ B, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      IsPreconnected N ∧ IsPreconnected (N \ B) ∧ x ∈ closure (N \ B))
    (q : X) : IsPreconnected (connectedComponent q \ B) := by
  let C := connectedComponent q
  let A : Set C := {x | x.val ∉ B}
  have hOpenA : IsOpen A := continuous_subtype_val.isOpen_preimage _ hB.isOpen_compl
  have hC : IsPreconnected C := isPreconnected_connectedComponent
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hRestrict (x : C) (hx : x.val ∈ B) : ∃ V : Set C, IsOpen V ∧ x ∈ V ∧
      IsPreconnected (V ∩ A) ∧ x ∈ closure (V ∩ A) := by
    obtain ⟨N, hOpenN, hxN, hN, hNB, hClos⟩ := hChart x.val hx
    have hNSub : N ⊆ C := by
      have h := hN.subset_connectedComponent hxN
      have hxq : x.val ∈ connectedComponent q := x.property
      rw [← connectedComponent_eq hxq] at h
      exact h
    let V : Set C := Subtype.val ⁻¹' N
    have hImage : Subtype.val '' (V ∩ A) = N \ B := by
      apply Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact hy
      · intro y hy
        exact ⟨⟨y, hNSub hy.1⟩, hy, rfl⟩
    refine ⟨V, continuous_subtype_val.isOpen_preimage _ hOpenN, hxN,
      IsInducing.subtypeVal.isPreconnected_image.mp (hImage.symm ▸ hNB), ?_⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hImage]
    exact hClos
  have hDense : Dense A := by
    intro x
    by_cases hx : x ∈ A
    · exact subset_closure hx
    · obtain ⟨V, _, _, _, hv⟩ := hRestrict x (of_not_not hx)
      exact closure_mono inter_subset_right hv
  have hPre : IsPreconnected A := isPreconnected_of_dense_open_with_local_boundary hOpenA hDense (by
    intro x hx
    obtain ⟨V, hOpen, hMem, hV, _⟩ := hRestrict x (of_not_not hx)
    exact ⟨V, hOpen, hMem, hV⟩)
  have hImage : Subtype.val '' A = C \ B := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · intro x hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  exact hImage ▸ hPre.image _ continuous_subtype_val.continuousOn

end SaariVerification
