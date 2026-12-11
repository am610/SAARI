import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr

namespace SaariVerification

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
variable {Y : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]

/-- Every component of an open sublevel contains a local minimum when
the corresponding closed sublevel is compact. -/
theorem exists_localMin_in_strictSublevel_component (f : X → Y) (hf : Continuous f) (a : Y)
    (hCompact : IsCompact {x | f x ≤ a}) {x : X} (hx : f x < a) :
    ∃ y ∈ connectedComponentIn {x | f x < a} x, IsLocalMin f y := by
  let S := {z | f z < a}
  let C := connectedComponentIn S x
  have hS : IsOpen S := isOpen_lt hf continuous_const
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hClosure : closure C ⊆ {z | f z ≤ a} :=
    closure_minimal (fun z hz => (show f z < a from hCS hz).le) (isClosed_le hf continuous_const)
  have hK : IsCompact (closure C) := hCompact.of_isClosed_subset isClosed_closure hClosure
  obtain ⟨y, hy, hMin⟩ := hK.exists_isMinOn ⟨x, subset_closure hxC⟩ hf.continuousOn
  have hyS : y ∈ S := (hMin (subset_closure hxC)).trans_lt hx
  have hMiddle : IsPreconnected (closure C ∩ S) :=
    isPreconnected_connectedComponentIn.subset_closure (fun z hz => ⟨subset_closure hz, hCS hz⟩) inter_subset_left
  have hyC : y ∈ C := hMiddle.subset_connectedComponentIn ⟨subset_closure hxC, hx⟩ inter_subset_right ⟨hy, hyS⟩
  refine ⟨y, hyC, ?_⟩
  exact Filter.mem_of_superset (hS.connectedComponentIn.mem_nhds hyC) (fun _ hz => hMin (subset_closure hz))

/-- A family of symmetries acting transitively on the local minima also
acts transitively on the components of each compact strict sublevel. -/
theorem strictSublevel_components_transitive_below (f : X → Y) (hf : Continuous f) (a : Y)
    (hCompact : IsCompact {x | f x ≤ a}) {G : Type*} (e : G → X ≃ₜ X)
    (hInv : ∀ g x, f (e g x) = f x)
    (hMin : ∀ x y, f x < a → f y < a → IsLocalMin f x → IsLocalMin f y → ∃ g, e g x = y)
    {x y : X} (hx : f x < a) (hy : f y < a) :
    ∃ g, e g x ∈ connectedComponentIn {z | f z < a} y := by
  let S := {z | f z < a}
  obtain ⟨p, hp, hpMin⟩ := exists_localMin_in_strictSublevel_component f hf a hCompact hx
  obtain ⟨q, hq, hqMin⟩ := exists_localMin_in_strictSublevel_component f hf a hCompact hy
  obtain ⟨g, hg⟩ := hMin p q (connectedComponentIn_subset S x hp)
    (connectedComponentIn_subset S y hq) hpMin hqMin
  have hImage : IsPreconnected (e g '' connectedComponentIn S x) :=
    isPreconnected_connectedComponentIn.image _ (e g).continuous.continuousOn
  have hSub : e g '' connectedComponentIn S x ⊆ S := by
    rintro z ⟨w, hw, rfl⟩
    have hwS : w ∈ S := connectedComponentIn_subset S x hw
    change f (e g w) < a
    rwa [hInv]
  have hqImage : q ∈ e g '' connectedComponentIn S x := ⟨p, hp, hg⟩
  have hIn : e g x ∈ connectedComponentIn S q :=
    hImage.subset_connectedComponentIn hqImage hSub ⟨x, mem_connectedComponentIn hx, rfl⟩
  exact ⟨g, connectedComponentIn_eq hq ▸ hIn⟩

/-- Transitivity of minima on the whole space suffices for each sublevel. -/
theorem strictSublevel_components_transitive (f : X → Y) (hf : Continuous f) (a : Y)
    (hCompact : IsCompact {x | f x ≤ a}) {G : Type*} (e : G → X ≃ₜ X)
    (hInv : ∀ g x, f (e g x) = f x)
    (hMin : ∀ x y, IsLocalMin f x → IsLocalMin f y → ∃ g, e g x = y)
    {x y : X} (hx : f x < a) (hy : f y < a) :
    ∃ g, e g x ∈ connectedComponentIn {z | f z < a} y :=
  strictSublevel_components_transitive_below f hf a hCompact e hInv
    (fun p q _ _ => hMin p q) hx hy

/-- A preconnected set of local maxima in a compact superlevel meets every
component when it contains all of the local maxima in that superlevel. -/
theorem strictSuperlevel_isPreconnected_of_localMax_set (f : X → Y) (hf : Continuous f) (a : Y)
    (hCompact : IsCompact {x | a ≤ f x}) {K : Set X} (hK : IsPreconnected K)
    (hKS : K ⊆ {x | a < f x}) (hMax : ∀ x, a < f x → IsLocalMax f x → x ∈ K) :
    IsPreconnected {x | a < f x} := by
  let S := {x | a < f x}
  have hHit {x : X} (hx : x ∈ S) : ∃ z ∈ connectedComponentIn S x, z ∈ K := by
    obtain ⟨z, hz, hzMax⟩ := exists_localMin_in_strictSublevel_component (Y := Yᵒᵈ) f hf a hCompact hx
    exact ⟨z, hz, hMax z (connectedComponentIn_subset S x hz) hzMax⟩
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    obtain ⟨p, hp, hpK⟩ := hHit hx
    have he : S = connectedComponentIn S x := by
      refine subset_antisymm ?_ (connectedComponentIn_subset S x)
      intro y hy
      obtain ⟨q, hq, hqK⟩ := hHit hy
      have hpQ : p ∈ connectedComponentIn S q := hK.subset_connectedComponentIn hqK hKS hpK
      have hpY : p ∈ connectedComponentIn S y := (connectedComponentIn_eq hq) ▸ hpQ
      have hXY : connectedComponentIn S y = connectedComponentIn S x :=
        (connectedComponentIn_eq hpY).trans (connectedComponentIn_eq hp).symm
      exact hXY ▸ mem_connectedComponentIn hy
    change IsPreconnected S
    rw [he]
    exact isPreconnected_connectedComponentIn
  · change IsPreconnected S
    simpa only [not_nonempty_iff_eq_empty.mp hS] using (isPreconnected_empty : IsPreconnected (∅ : Set X))

end SaariVerification
