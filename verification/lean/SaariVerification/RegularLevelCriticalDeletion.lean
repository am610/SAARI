import SaariVerification.ClosedConnectedCover
import SaariVerification.RegularLevelTopology

namespace SaariVerification

open Set Filter Topology

private theorem image_connectedComponentIn_subtype_eq {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUV : U ⊆ V) {x : V} (hx : x.val ∈ U) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' U) x = connectedComponentIn U x.val := by
  let C := connectedComponentIn U x.val
  let T := (Subtype.val : V → X) ⁻¹' C
  have hVal : (Subtype.val : V → X) '' T = C := by
    apply image_preimage_eq_of_subset
    rw [Subtype.range_val]
    exact (connectedComponentIn_subset U x.val).trans hUV
  apply subset_antisymm
  · have hImage := continuous_subtype_val.image_connectedComponentIn_subset (show x ∈ (Subtype.val : V → X) ⁻¹' U from hx)
    exact hImage.trans (connectedComponentIn_mono _ (image_preimage_subset _ _))
  · have hT : IsPreconnected T := IsInducing.subtypeVal.isPreconnected_image.mp
      (hVal.symm ▸ (isPreconnected_connectedComponentIn : IsPreconnected C))
    have hSub : T ⊆ (Subtype.val : V → X) ⁻¹' U := preimage_mono (connectedComponentIn_subset U x.val)
    have hComponent := hT.subset_connectedComponentIn (show x ∈ T from mem_connectedComponentIn hx) hSub
    change C ⊆ _
    rw [← hVal]
    exact image_mono hComponent

/-- Deleting a closed part of the level preserves component transitivity
if the remaining ambient space is simply connected and locally path
connected, the upper side is connected, and the lower components act
transitively under the symmetries. -/
theorem level_components_transitive_after_level_deletion {X G : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (a : ℝ) (V : Set X) (hV : IsOpen V)
    [NormalSpace V] [SimplyConnectedSpace V] [LocPathConnectedSpace V]
    (hKeep : Vᶜ ⊆ {x | f x = a}) (e : G → X ≃ₜ X)
    (hInv : ∀ g x, f (e g x) = f x) (hPreserve : ∀ g x, x ∈ V ↔ e g x ∈ V)
    (hUpper : IsConnected {x | a < f x}) (hMax : ∀ p ∈ V, f p = a → ¬IsLocalMax f p)
    (hApproach : ∀ p ∈ V, f p = a → ∃ x, f x < a ∧ p ∈ closure (connectedComponentIn {z | f z < a} x))
    (hAction : ∀ x y, f x < a → f y < a → ∃ g, e g x ∈ connectedComponentIn {z | f z < a} y)
    {p q : X} (hp : p ∈ V) (hq : q ∈ V) (hpL : f p = a) (hqL : f q = a) :
    ∃ g, ∃ S ⊆ {w | w ∈ V ∧ f w = a}, IsPreconnected S ∧ e g p ∈ S ∧ q ∈ S := by
  let φ (x : V) := f x.val
  let E (g : G) : V ≃ₜ V := (e g).subtype (hPreserve g)
  let U := {x | f x < a}
  have hφ : Continuous φ := hf.comp continuous_subtype_val
  have hVLower : U ⊆ V := by
    intro x hx
    by_contra h
    exact (show f x < a from hx).ne (hKeep h)
  have hVUpper : {x | a < f x} ⊆ V := by
    intro x hx
    by_contra h
    exact (show a < f x from hx).ne (hKeep h).symm
  have hNoMax (p : V) (hp : φ p = a) : ¬IsLocalMax φ p := by
    intro h
    apply hMax p.val p.property hp
    have he : ∀ᶠ q in 𝓝[V] p.val, f q ≤ f p.val := by
      rw [← map_nhds_subtype_val p]
      exact h
    rwa [nhdsWithin_eq_nhds.mpr (hV.mem_nhds p.property)] at he
  have hPreimage : (Subtype.val : V → X) '' {x | a < φ x} = {x | a < f x} := by
    change (Subtype.val : V → X) '' ((Subtype.val : V → X) ⁻¹' {x | a < f x}) = _
    apply image_preimage_eq_of_subset
    rw [Subtype.range_val]
    exact hVUpper
  have hUpper' : IsConnected {x : V | a < φ x} := by
    refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.mp (hPreimage.symm ▸ hUpper.isPreconnected)⟩
    obtain ⟨x, hx⟩ := hUpper.nonempty
    exact ⟨⟨x, hVUpper hx⟩, hx⟩
  have hWeakUpper : IsConnected {x : V | a ≤ φ x} := by
    rw [← closure_strictSuperlevel_eq φ hφ a hNoMax]
    exact hUpper'.closure
  have hApproach' (p : V) (hp : φ p = a) : ∃ x : V, φ x < a ∧
      p ∈ closure (connectedComponentIn {z | φ z < a} x) := by
    obtain ⟨x, hx, hC⟩ := hApproach p.val p.property hp
    refine ⟨⟨x, hVLower hx⟩, hx, ?_⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    change p.val ∈ closure ((Subtype.val : V → X) '' connectedComponentIn
      ((Subtype.val : V → X) ⁻¹' U) (⟨x, hVLower hx⟩ : V))
    rwa [image_connectedComponentIn_subtype_eq hVLower (show x ∈ U from hx)]
  have hAction' (x y : V) (hx : φ x < a) (hy : φ y < a) :
      ∃ g, E g x ∈ connectedComponentIn {z | φ z < a} y := by
    obtain ⟨g, hg⟩ := hAction x.val y.val hx hy
    have hm : e g x.val ∈ (Subtype.val : V → X) '' connectedComponentIn ((Subtype.val : V → X) ⁻¹' U) y := by
      rwa [image_connectedComponentIn_subtype_eq hVLower (show y.val ∈ U from hy)]
    obtain ⟨r, hr, hrEq⟩ := hm
    exact ⟨g, (show r = E g x from Subtype.ext hrEq) ▸ hr⟩
  have hBoundary (x : V) (_ : φ x < a) :
      IsPreconnected (closure (connectedComponentIn {z | φ z < a} x) \ connectedComponentIn {z | φ z < a} x) :=
    strictSublevel_component_boundary_preconnected φ hφ a
      (fun _ _ => isPreconnected_inter_of_closed_cover) hWeakUpper x
  obtain ⟨g, S, hS, hConn, hg, hqS⟩ := level_components_transitive_of_strictSublevel φ hφ a E
    (fun g x => hInv g x.val) hBoundary hApproach' hAction' (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hpL hqL
  refine ⟨g, Subtype.val '' S, ?_, hConn.image _ continuous_subtype_val.continuousOn, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, hS hx⟩
  · exact ⟨E g ⟨p, hp⟩, hg, rfl⟩
  · exact ⟨⟨q, hq⟩, hqS, rfl⟩

end SaariVerification
