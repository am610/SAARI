import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

namespace SaariVerification

open Set Real Topology

/-- The exponential from the real line onto the unit circle is a covering. -/
theorem circleExp_isCoveringMap : IsCoveringMap Circle.exp := by
  classical
  let K := AddSubgroup.zmultiples (2 * π : ℝ)
  letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  letI : DiscreteTopology K := inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π : ℝ)))
  have hK (r : ℝ) : r ∈ K ↔ Circle.exp r = 1 := by
    rw [Circle.exp_eq_one, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, eq_comm]
  have hTrivialization (z : Circle) : ∃ t : Trivialization K Circle.exp, z ∈ t.baseSet := by
    obtain ⟨e, hArg, hExp⟩ := isLocalHomeomorph_circleExp (Complex.arg z)
    have hSec {w : Circle} (hw : w ∈ e.target) : Circle.exp (e.symm w) = w := by
      rw [hExp]
      exact e.right_inv hw
    have hz : z ∈ e.target := by
      have h := e.map_source hArg
      rw [← hExp, Circle.exp_arg] at h
      exact h
    let offset (r : ℝ) : K := if hr : Circle.exp r ∈ e.target then
      ⟨r - e.symm (Circle.exp r), (hK _).mpr (by rw [Circle.exp_sub, hSec hr, div_self'])⟩ else 0
    have hOffset : ContinuousOn offset (Circle.exp ⁻¹' e.target) := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      refine (continuousOn_id.sub (e.continuousOn_invFun.comp Circle.exp.continuous.continuousOn
        (fun _ hr => hr))).congr ?_
      intro r hr
      change (offset r : ℝ) = _
      simp only [offset, dif_pos (show Circle.exp r ∈ e.target from hr)]
      rfl
    have hInv {q : Circle × K} (hq : q.1 ∈ e.target) :
        Circle.exp (e.symm q.1 + q.2.val) = q.1 := by
      rw [Circle.exp_add, hSec hq, (hK _).mp q.2.property, mul_one]
    let t : Trivialization K Circle.exp :=
      { toFun := fun r => (Circle.exp r, offset r)
        invFun := fun q => e.symm q.1 + q.2.val
        source := Circle.exp ⁻¹' e.target
        target := e.target ×ˢ univ
        map_source' := fun _ hr => ⟨hr, trivial⟩
        map_target' := by
          intro q hq
          change Circle.exp (e.symm q.1 + q.2.val) ∈ e.target
          rw [hInv (q := q) hq.1]
          exact hq.1
        left_inv' := by
          intro r hr
          change e.symm (Circle.exp r) + (offset r).val = r
          simp only [offset, dif_pos (show Circle.exp r ∈ e.target from hr)]
          ring
        right_inv' := by
          intro q hq
          have hq' : q.1 ∈ e.target := hq.1
          refine Prod.ext (hInv hq') (Subtype.ext ?_)
          have hq'' : Circle.exp (e.symm q.1 + q.2.val) ∈ e.target := (hInv hq').symm ▸ hq'
          change (offset (e.symm q.1 + q.2.val)).val = q.2.val
          simp only [offset, dif_pos hq'', hInv hq', add_sub_cancel_left]
        open_source := Circle.exp.continuous.isOpen_preimage _ e.open_target
        open_target := e.open_target.prod isOpen_univ
        continuousOn_toFun := Circle.exp.continuous.continuousOn.prodMk hOffset
        continuousOn_invFun := (e.continuousOn_invFun.comp continuous_fst.continuousOn
          (fun _ hq => hq.1)).add (continuous_subtype_val.comp continuous_snd).continuousOn
        baseSet := e.target
        open_baseSet := e.open_target
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ => rfl }
    exact ⟨t, hz⟩
  exact IsCoveringMap.mk Circle.exp (fun _ => K) (fun z => (hTrivialization z).choose)
    (fun z => (hTrivialization z).choose_spec)

/-- The intersection of two closed preconnected sets covering a simply
connected, locally path-connected normal space is preconnected. -/
theorem isPreconnected_inter_of_closed_cover {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [SimplyConnectedSpace X] [LocPathConnectedSpace X] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hCover : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  classical
  intro U V hU hV hUV hLeft hRight
  by_contra hNone
  let S := A ∩ B
  let T₀ := S ∩ U
  let T₁ := S ∩ V
  have hDisj : Disjoint T₀ T₁ := disjoint_left.mpr fun x hx hy => hNone ⟨x, hx.1, hx.2, hy.2⟩
  have hS : IsClosed S := hA.inter hB
  have hEq₀ : T₀ = S ∩ Vᶜ := by
    ext x
    refine ⟨fun hx => ⟨hx.1, fun hv => hNone ⟨x, hx.1, hx.2, hv⟩⟩, ?_⟩
    exact fun hx => ⟨hx.1, (hUV hx.1).resolve_right hx.2⟩
  have hEq₁ : T₁ = S ∩ Uᶜ := by
    ext x
    refine ⟨fun hx => ⟨hx.1, fun hu => hNone ⟨x, hx.1, hu, hx.2⟩⟩, ?_⟩
    exact fun hx => ⟨hx.1, (hUV hx.1).resolve_left hx.2⟩
  obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed
    (hEq₀.symm ▸ hS.inter hV.isClosed_compl) (hEq₁.symm ▸ hS.inter hU.isClosed_compl) hDisj
  let G (x : X) : ℝ := π * g x
  have hG : Continuous G := continuous_const.mul g.continuous
  have hG₀ {x : X} (hx : x ∈ T₀) : G x = 0 := by simp [G, show g x = 0 from hg₀ hx]
  have hG₁ {x : X} (hx : x ∈ T₁) : G x = π := by simp [G, show g x = 1 from hg₁ hx]
  have hExpEq {x : X} (hx : x ∈ S) : Circle.exp (G x) = Circle.exp (-G x) := by
    rcases hUV hx with hxu | hxv
    · rw [hG₀ ⟨hx, hxu⟩, neg_zero]
    · rw [hG₁ ⟨hx, hxv⟩]
      exact Circle.exp_eq_exp.mpr ⟨1, by simp only [Int.cast_one, one_mul]; ring⟩
  have hAcB : Aᶜ ⊆ B := by
    intro x hx
    exact (show x ∈ A ∪ B from hCover.symm ▸ mem_univ x).resolve_left hx
  let f : C(X, Circle) := ⟨A.piecewise (Circle.exp ∘ G) (Circle.exp ∘ fun x => -G x),
    (Circle.exp.continuous.comp hG).piecewise (fun x hx => by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hExpEq ⟨hA.closure_eq ▸ hx.1, closure_minimal hAcB hB hx.2⟩)
      (Circle.exp.continuous.comp hG.neg)⟩
  have hFA : EqOn f (Circle.exp ∘ G) A := fun x hx => piecewise_eq_of_mem A _ _ hx
  have hFB : EqOn f (Circle.exp ∘ fun x => -G x) B := by
    intro x hx
    by_cases hxa : x ∈ A
    · exact (hFA hxa).trans (hExpEq ⟨hxa, hx⟩)
    · exact piecewise_eq_of_not_mem A _ _ hxa
  obtain ⟨p, hp⟩ := hLeft
  have hpG := hG₀ hp
  have hpF : Circle.exp 0 = f p := by rw [hFA hp.1.1]; exact congrArg Circle.exp hpG.symm
  obtain ⟨F, hF, _⟩ := circleExp_isCoveringMap.existsUnique_continuousMap_lifts f p 0 hpF
  have hLift (x : X) : Circle.exp (F x) = f x := congrFun hF.2 x
  have hOnA : EqOn F G A := circleExp_isCoveringMap.eqOn_of_comp_eqOn hAc
    F.continuous.continuousOn hG.continuousOn (fun x hx => (hLift x).trans (hFA hx)) hp.1.1
    (hF.1.trans hpG.symm)
  have hOnB : EqOn F (fun x => -G x) B := circleExp_isCoveringMap.eqOn_of_comp_eqOn hBc
    F.continuous.continuousOn hG.neg.continuousOn (fun x hx => (hLift x).trans (hFB hx)) hp.1.2
    (by rw [hF.1, hpG, neg_zero])
  obtain ⟨q, hq⟩ := hRight
  have hOpp : G q = -(G q) := (hOnA hq.1.1).symm.trans (hOnB hq.1.2)
  linarith only [hOpp, hG₁ hq, Real.pi_pos]

end SaariVerification
