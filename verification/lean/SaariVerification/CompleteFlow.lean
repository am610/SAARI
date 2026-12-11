import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

/-!
A smooth autonomous vector field has a complete solution from any point
in a compact set preserved by local solutions. A smooth cutoff supplies
a bounded globally Lipschitz vector field. Uniqueness then keeps its
solution in the compact set.
-/
namespace SaariVerification

open Filter Metric Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_complete_lipschitz_flow {V : E → E} {L : ℝ≥0} {C : ℝ}
    (hL : LipschitzWith L V) (hC : ∀ x, ‖V x‖ ≤ C) (t₀ : ℝ) (x₀ : E) :
    ∃ f : ℝ → E, f t₀ = x₀ ∧ ∀ t, HasDerivAt f (V (f t)) t := by
  classical
  have hC₀ := (norm_nonneg _).trans (hC x₀)
  have localFlow : ∀ r : Ioi (0 : ℝ), ∃ f : ℝ → E, f t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - (r : ℝ)) (t₀ + (r : ℝ)), HasDerivAt f (V (f t)) t := by
    intro r
    have hr : 0 < (r : ℝ) := r.property
    have hp : IsPicardLindelof (fun _ => V) (t₀ - r) t₀ (t₀ + r) x₀ L (C * r) C :=
      { ht₀ := ⟨by linarith, by linarith⟩
        hR := mul_nonneg hC₀ hr.le
        lipschitz := fun _ _ => hL.lipschitzOnWith
        cont := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hC x
        C_mul_le_R := by rw [add_sub_cancel_left, sub_sub_cancel, max_self] }
    obtain ⟨f, hzero, hdiff⟩ := hp.exists_forall_hasDerivWithinAt_Icc_eq x₀
    exact ⟨f, hzero, fun t ht => (hdiff t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose F hF₀ hF using localFlow
  let W (r : Ioi (0 : ℝ)) := Ioo (t₀ - (r : ℝ)) (t₀ + (r : ℝ))
  have hSame (r s : Ioi (0 : ℝ)) (t : ℝ) (hr : t ∈ W r) (hs : t ∈ W s) :
      F r t = F s t := by
    have h₀ (u : Ioi (0 : ℝ)) : t₀ ∈ W u :=
      ⟨sub_lt_self _ u.property, lt_add_of_pos_right _ u.property⟩
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ => V) (s := fun _ => univ) (K := L)
      (fun _ _ => hL.lipschitzOnWith)
      (show t₀ ∈ Ioo (max (t₀ - r) (t₀ - s)) (min (t₀ + r) (t₀ + s)) from
        ⟨max_lt (h₀ r).1 (h₀ s).1, lt_min (h₀ r).2 (h₀ s).2⟩)
      (fun u hu => ⟨hF r u ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩,
        trivial⟩)
      (fun u hu => ⟨hF s u ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩,
        trivial⟩)
      ((hF₀ r).trans (hF₀ s).symm)
    exact ⟨max_lt hr.1 hs.1, lt_min hr.2 hs.2⟩
  let radius (t : ℝ) : Ioi (0 : ℝ) := ⟨|t - t₀| + 1, by
    change 0 < |t - t₀| + 1
    positivity⟩
  have htime (t : ℝ) : t ∈ W (radius t) := by
    change t₀ - (|t - t₀| + 1) < t ∧ t < t₀ + (|t - t₀| + 1)
    constructor
    · linarith only [neg_abs_le (t - t₀)]
    · linarith only [le_abs_self (t - t₀)]
  let f (t : ℝ) := F (radius t) t
  refine ⟨f, hF₀ _, fun t => ?_⟩
  have he : f =ᶠ[𝓝 t] F (radius t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (htime t)] with u hu
    exact hSame (radius u) (radius t) u (htime u) hu
  exact (hF (radius t) t (htime t)).congr_of_eventuallyEq he

variable [FiniteDimensional ℝ E]

/-- A compact set that is locally invariant for a smooth autonomous
    vector field contains complete solutions through all of its points. -/
theorem exists_complete_flow_in_compact {V : E → E} (hV : ContDiff ℝ 1 V)
    {K : Set E} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∀ t : ℝ, ∃ f : ℝ → E, f t = x ∧
      ∀ᶠ τ in 𝓝 t, HasDerivAt f (V (f τ)) τ ∧ f τ ∈ K)
    (t₀ : ℝ) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ f : ℝ → E, f t₀ = x₀ ∧ ∀ t, HasDerivAt f (V (f t)) t ∧ f t ∈ K := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E)
  let r := max 1 M
  let φ : ContDiffBump (0 : E) := ⟨r, r + 1, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_add_one _⟩
  let W (x : E) := φ x • V x
  have hcut (x : E) (hx : x ∈ K) : W x = V x := by
    dsimp only [W]
    rw [φ.one_of_mem_closedBall ((closedBall_subset_closedBall (le_max_right _ _)) (hM hx)),
      one_smul]
  have hW : ContDiff ℝ 1 W := φ.contDiff.smul hV
  have hWs : HasCompactSupport W := φ.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWs hW le_rfl
  obtain ⟨C, hC⟩ := hWs.exists_bound_of_continuous hW.continuous
  obtain ⟨f, hf₀, hf⟩ := exists_complete_lipschitz_flow hL hC t₀ x₀
  have hclosed : IsClosed (f ⁻¹' K) := hK.isClosed.preimage
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt))
  have hopen : IsOpen (f ⁻¹' K) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨g, hg₀, hg⟩ := hlocal (f t) ht t
    have he : f =ᶠ[𝓝 t] g :=
      ODE_solution_unique_of_eventually
        (v := fun _ => W) (s := fun _ => univ) (K := L)
        (Eventually.of_forall (fun _ => hL.lipschitzOnWith))
        (Eventually.of_forall (fun τ => ⟨hf τ, trivial⟩))
        (hg.mono (fun τ h => ⟨by
          change HasDerivAt g (W (g τ)) τ
          rw [hcut (g τ) h.2]
          exact h.1, trivial⟩))
        hg₀.symm
    filter_upwards [he, hg] with τ hτ hgτ
    change f τ ∈ K
    rw [hτ]
    exact hgτ.2
  have ht₀ : t₀ ∈ f ⁻¹' K := by
    change f t₀ ∈ K
    rwa [hf₀]
  have hpre : f ⁻¹' K = univ := by
    rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
    · exact False.elim (show t₀ ∈ (∅ : Set ℝ) from h ▸ ht₀)
    · exact h
  refine ⟨f, hf₀, fun t => ?_⟩
  have ht : f t ∈ K := show t ∈ f ⁻¹' K from hpre.symm ▸ mem_univ t
  exact ⟨hcut (f t) ht ▸ hf t, ht⟩

end SaariVerification
