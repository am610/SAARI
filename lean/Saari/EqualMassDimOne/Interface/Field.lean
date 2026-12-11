import Saari.EqualMassDimOne.Prelude
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Equal-Mass (`d ∈ {1, 2}`): Differential Phase Field, Grönwall Subinterval Rigidity, Complete Curve Places, & DVR Formal Power-Series Chain Rule (`0 sorry`)

Provides the pure-algebraic differential-field and discrete-valuation-ring infrastructure shared by
`no_dim_one` (`d = 1`) and `no_dim_two` (`d = 2`), with `0 sorry` and `0` custom axioms:
1. **`sqDistZariskiDim_le_zero_of_subinterval` (`0 sorry`):**
   Polynomial local Lipschitz + Grönwall ODE uniqueness on `jetFlow17` proving that if a centered
   unit-inertia `Fin 4` Newtonian trajectory has `sqDistZariskiDim a' b' z ≤ 0` on any nonempty open
   subinterval `Ioo a' b' ⊆ Ioo a b`, then `sqDistZariskiDim a b z ≤ 0` globally on `Ioo a b`.
2. **`exists_prime_diff_jetVanishingIdeal`, `quotientDerivation`, & `fractionRingDerivation` (`0 sorry`):**
   Noetherian open-subinterval stabilization producing a nonempty subinterval `Ioo a_* b_* ⊆ Ioo a b`
   whose 17-variable complexified phase vanishing ideal `P₁₇` is automatically prime and closed under
   the Newtonian polynomial Lie derivative, inducing an honest `ℂ`-derivation `D` on
   `A₁₇ = ℂ[X₀..X₁₆] ⧸ P₁₇` and its fraction field `L = FractionRing A₁₇` while preserving positive
   `sqDistZariskiDim`.
3. **`mem_domain_of_mem_all_maxIdeal_localizations` & `eq_const_of_integral_over_poly_and_inv` (`0 sorry`):**
   Complete projective curve pole-free constant criterion (`O_+ ∩ O_- = ℂ`): any element of a field
   extension `L / ℂ(T)` with nonnegative valuation at all nonzero primes of `O_+ = integralClosure ℂ[T] L`
   and `O_- = integralClosure ℂ[T⁻¹] L` lies in `ℂ`.
4. **`dvr_powerSeries_embedding_with_chain_rule` (`0 sorry`):**
   Formal Taylor / Laurent embedding `ψ_L : FractionRing R_v →ₐ[κ] FractionRing (PowerSeries κ)` at
   every DVR `R_v` with residue section `κ` and uniformizer `ϖ`, mapping `ϖ ↦ PowerSeries.X`,
   preserving valuation `(ψ_v x).order = addVal R_v x`, and satisfying the exact formal Laurent
   chain rule `ψ_L (D f) = ψ_L (D ϖ) * derivFracPS (ψ_L f)`.
-/

open scoped BigOperators NNReal Polynomial
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Polynomial Local Lipschitz & Grönwall Subinterval Rigidity (`0 sorry`) -/

private lemma aeval_bounded_and_lipschitz_closedBall {m : ℕ}
    (P : MvPolynomial (Fin m) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    let B : Set (Fin m → ℝ) := Metric.closedBall 0 R
    ∃ (M K : ℝ≥0),
      (∀ x ∈ B, ‖MvPolynomial.aeval x P‖ ≤ (M : ℝ)) ∧
      LipschitzOnWith K (fun x : Fin m → ℝ => MvPolynomial.aeval x P) B := by
  intro B
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖c‖₊, 0, ?_, ?_⟩
    · intro x _; simp
    · simp
  | add p q ihp ihq =>
    rcases ihp with ⟨Mp, Kp, hMp, hKp⟩
    rcases ihq with ⟨Mq, Kq, hMq, hKq⟩
    refine ⟨Mp + Mq, Kp + Kq, ?_, ?_⟩
    · intro x hx
      rw [map_add]
      exact (norm_add_le _ _).trans (by push_cast; linarith [hMp x hx, hMq x hx])
    · simpa only [map_add] using hKp.add hKq
  | mul_X p i ihp =>
    rcases ihp with ⟨Mp, Kp, hMp, hKp⟩
    let Rnn : ℝ≥0 := ⟨R, hR⟩
    have hx_coord : ∀ x ∈ B, ‖x i‖ ≤ (Rnn : ℝ) := fun x hx => by
      have hx' : ‖x‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
      exact (norm_le_pi_norm x i).trans hx'
    refine ⟨Mp * Rnn, Kp * Rnn + Mp, ?_, ?_⟩
    · intro x hx
      rw [map_mul, MvPolynomial.aeval_X, norm_mul]
      push_cast
      exact mul_le_mul (hMp x hx) (hx_coord x hx) (norm_nonneg _) (NNReal.coe_nonneg Mp)
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simp only [map_mul, MvPolynomial.aeval_X, dist_eq_norm]
      have hdecomp : MvPolynomial.aeval x p * x i - MvPolynomial.aeval y p * y i =
          (MvPolynomial.aeval x p - MvPolynomial.aeval y p) * x i +
            MvPolynomial.aeval y p * (x i - y i) := by ring
      rw [hdecomp]
      have h1 : ‖MvPolynomial.aeval x p - MvPolynomial.aeval y p‖ ≤ (Kp : ℝ) * dist x y := by
        rw [← dist_eq_norm]; exact hKp.dist_le_mul x hx y hy
      have h2 : ‖x i - y i‖ ≤ dist x y := by
        rw [dist_eq_norm]; exact norm_le_pi_norm (x - y) i
      calc ‖(MvPolynomial.aeval x p - MvPolynomial.aeval y p) * x i +
              MvPolynomial.aeval y p * (x i - y i)‖
          ≤ ‖MvPolynomial.aeval x p - MvPolynomial.aeval y p‖ * ‖x i‖ +
              ‖MvPolynomial.aeval y p‖ * ‖x i - y i‖ := by
            exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ ((Kp : ℝ) * dist x y) * (Rnn : ℝ) + (Mp : ℝ) * dist x y :=
            add_le_add
              (mul_le_mul h1 (hx_coord x hx) (norm_nonneg _)
                (mul_nonneg (NNReal.coe_nonneg Kp) dist_nonneg))
              (mul_le_mul (hMp y hy) h2 (norm_nonneg _) (NNReal.coe_nonneg Mp))
        _ = ((Kp * Rnn + Mp : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma polyVec_lipschitzOnWith_closedBall {m : ℕ}
    (V : Fin m → MvPolynomial (Fin m) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fun (x : Fin m → ℝ) (k : Fin m) => MvPolynomial.aeval x (V k))
        (Metric.closedBall 0 R) := by
  choose _ K_fn _ hK_fn using fun k : Fin m => aeval_bounded_and_lipschitz_closedBall (V k) hR
  let K : ℝ≥0 := Finset.univ.sup K_fn
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)]
  intro k
  have hk : (K_fn k : ℝ) ≤ (K : ℝ) := by exact_mod_cast Finset.le_sup (Finset.mem_univ k)
  exact ((hK_fn k).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)

private lemma pi_poly_eq_const_forward {m : ℕ}
    (V : Fin m → MvPolynomial (Fin m) ℝ) {a b : ℝ} {γ : ℝ → Fin m → ℝ}
    (hd : ∀ t ∈ Ioo a b, ∀ k : Fin m,
      HasDerivAt (fun s => γ s k) (MvPolynomial.aeval (γ t) (V k)) t)
    {t0 t1 : ℝ} (ht0 : t0 ∈ Ioo a b) (ht01 : t0 ≤ t1) (ht1b : t1 < b)
    (hV0 : ∀ k : Fin m, MvPolynomial.aeval (γ t0) (V k) = 0) :
    γ t1 = γ t0 := by
  have hsub : Icc t0 t1 ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_lt_of_le ht0.1 ht.1, lt_of_le_of_lt ht.2 ht1b⟩
  have hcont : ContinuousOn γ (Icc t0 t1) :=
    continuousOn_pi.mpr fun k t ht =>
      (hd t (hsub ht) k).continuousAt.continuousWithinAt
  have hbdd : Bornology.IsBounded (γ '' Icc t0 t1) :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded
  obtain ⟨R0, hR0⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin m → ℝ)).mp hbdd
  let R : ℝ := max R0 0
  have hR_nonneg : 0 ≤ R := le_max_right R0 0
  have hmem_ball : ∀ t ∈ Icc t0 t1, γ t ∈ Metric.closedBall (0 : Fin m → ℝ) R := fun t ht =>
    Metric.closedBall_subset_closedBall (le_max_left R0 0) (hR0 ⟨t, ht, rfl⟩)
  obtain ⟨K, hLip⟩ := polyVec_lipschitzOnWith_closedBall V hR_nonneg
  let vField : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun _ x k => MvPolynomial.aeval x (V k)
  let g : ℝ → Fin m → ℝ := fun _ => γ t0
  have hf_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt γ (vField t (γ t)) (Ici t) t := by
    intro t ht
    have ht_cc : t ∈ Icc t0 t1 := ⟨ht.1, ht.2.le⟩
    exact (hasDerivAt_pi.mpr (hd t (hsub ht_cc))).hasDerivWithinAt
  have hg_deriv : ∀ t ∈ Ico t0 t1, HasDerivWithinAt g (vField t (g t)) (Ici t) t := by
    intro t _
    have hv0 : vField t (g t) = 0 := funext hV0
    rw [hv0]
    exact (hasDerivAt_const t (γ t0)).hasDerivWithinAt
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := vField) (s := fun _ => Metric.closedBall (0 : Fin m → ℝ) R) (K := K) (δ := 0)
    (fun _ _ => hLip)
    hcont hf_deriv (fun t ht => hmem_ball t ⟨ht.1, ht.2.le⟩)
    continuousOn_const hg_deriv
    (fun _ _ => hmem_ball t0 ⟨le_rfl, ht01⟩)
    (by simp)
  have hd0 := hgron t1 ⟨ht01, le_rfl⟩
  rw [zero_mul] at hd0
  exact dist_le_zero.mp hd0

/-- Autonomous polynomial ODE equilibrium propagation across an open interval `Ioo a b` (`0 sorry`). -/
lemma pi_poly_eq_const_of_deriv_eq_on_Ioo {m : ℕ}
    (V : Fin m → MvPolynomial (Fin m) ℝ) {a b : ℝ} {γ : ℝ → Fin m → ℝ}
    (hd : ∀ t ∈ Ioo a b, ∀ k : Fin m,
      HasDerivAt (fun s => γ s k) (MvPolynomial.aeval (γ t) (V k)) t)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo a b)
    (hV0 : ∀ k : Fin m, MvPolynomial.aeval (γ t0) (V k) = 0) :
    ∀ t ∈ Ioo a b, γ t = γ t0 := by
  intro t ht
  by_cases hle : t0 ≤ t
  · exact pi_poly_eq_const_forward V hd ht0 hle ht.2 hV0
  · have hlt : t ≤ t0 := le_of_not_ge hle
    let V_rev : Fin m → MvPolynomial (Fin m) ℝ := fun k => -V k
    let γ_rev : ℝ → Fin m → ℝ := fun s => γ (-s)
    have hd_rev : ∀ s ∈ Ioo (-b) (-a), ∀ k : Fin m,
        HasDerivAt (fun u => γ_rev u k) (MvPolynomial.aeval (γ_rev s) (V_rev k)) s := by
      intro s hs k
      have hms : -s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hc := (hd (-s) hms k).comp s (hasDerivAt_neg s)
      dsimp only [Function.comp_def, γ_rev, V_rev] at hc ⊢
      rw [map_neg]
      exact hc.congr_deriv (by ring)
    have hmt0 : -t0 ∈ Ioo (-b) (-a) := ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
    have hV0_rev : ∀ k : Fin m, MvPolynomial.aeval (γ_rev (-t0)) (V_rev k) = 0 := by
      intro k; dsimp only [γ_rev, V_rev]; rw [neg_neg, map_neg, hV0 k, neg_zero]
    have hrev := pi_poly_eq_const_forward V_rev hd_rev hmt0
      (neg_le_neg hlt) (by linarith [ht.1]) hV0_rev
    simpa only [γ_rev, neg_neg] using hrev

private lemma const_on_Ioo_of_sq_const {a b c : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo a b))
    (hf_sq : ∀ t ∈ Ioo a b, (f t) ^ 2 = c) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, f s = f t := by
  let S : Set ℝ := f '' Ioo a b
  have hconn : IsPreconnected S := isPreconnected_Ioo.image f hf_cont
  have hsub : S ⊆ {Real.sqrt c, -Real.sqrt c} := by
    rintro _ ⟨t, ht, rfl⟩
    have hsq := hf_sq t ht
    have hc_nn : 0 ≤ c := by rw [← hsq]; exact sq_nonneg _
    have h1 : (f t) ^ 2 = (Real.sqrt c) ^ 2 := by rw [hsq, Real.sq_sqrt hc_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> simp [h]
  have hfin : S.Finite := (Set.Finite.insert _ (Set.finite_singleton _)).subset hsub
  intro s hs t ht
  by_contra hne
  have hu : IsOpen (S \ {f s})ᶜ := isOpen_compl_iff.mpr ((hfin.subset Set.sdiff_subset).isClosed)
  have hv : IsOpen ({f s} : Set ℝ)ᶜ := isOpen_compl_iff.mpr isClosed_singleton
  have hcov : S ⊆ (S \ {f s})ᶜ ∪ ({f s} : Set ℝ)ᶜ := fun y _ => by
    by_cases hy : y = f s
    · left; simp [hy]
    · right; exact hy
  rcases hconn _ _ hu hv hcov ⟨f s, ⟨s, hs, rfl⟩, by simp⟩ ⟨f t, ⟨t, ht, rfl⟩, Ne.symm hne⟩
    with ⟨y, hyS, hyu, hyv⟩
  exact hyu ⟨hyS, hyv⟩

private lemma jetCurveC_deriv_zero_of_constant_distances
    {a b a' b' : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (hdist : ∀ i j : Fin 4, ∀ s ∈ Ioo a' b', ∀ t ∈ Ioo a' b',
      ‖z s j - z s i‖ = ‖z t j - z t i‖) :
    ∃ t0 ∈ Ioo a' b', ∀ k : Fin 17,
      MvPolynomial.aeval (jetCurveC z w t0) (jetFlow17 k) = 0 := by
  have hsub : Ioo a' b' ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  obtain ⟨hd17, _, hKT, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  let γ : ℝ → Fin 17 → ℝ := jetCurveC z w
  let t0 : ℝ := (a' + b') / 2
  have ht0 : t0 ∈ Ioo a' b' := ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
  have hγ_cont : ∀ k : Fin 17, ContinuousOn (fun t => γ t k) (Ioo a' b') := fun k t ht =>
    (hd17 t (hsub ht) k).continuousAt.continuousWithinAt
  have hderiv_zero_of_const : ∀ {k : Fin 17},
      (∀ t ∈ Ioo a' b', γ t k = γ t0 k) →
      ∀ t ∈ Ioo a' b', MvPolynomial.aeval (γ t) (jetFlow17 k) = 0 := by
    intro k hconst t ht
    have hceq : (fun s => γ s k) =ᶠ[nhds t] fun _ => γ t0 k :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a' b', isOpen_Ioo.mem_nhds ht, hconst⟩
    exact (hd17 t (hsub ht) k).unique ((hasDerivAt_const t (γ t0 k)).congr_of_eventuallyEq hceq)
  -- Coordinates `0` and `11..16` are immediately constant on `Ioo a' b'`:
  have h0_const : ∀ t ∈ Ioo a' b', γ t 0 = γ t0 0 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]
    rw [norm_sub_rev (z t 0) (z t 3), norm_sub_rev (z t0 0) (z t0 3)]
    exact hdist 0 3 t ht t0 ht0
  have h11_const : ∀ t ∈ Ioo a' b', γ t 11 = γ t0 11 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 0 1 t ht t0 ht0]
  have h12_const : ∀ t ∈ Ioo a' b', γ t 12 = γ t0 12 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 0 2 t ht t0 ht0]
  have h13_const : ∀ t ∈ Ioo a' b', γ t 13 = γ t0 13 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 0 3 t ht t0 ht0]
  have h14_const : ∀ t ∈ Ioo a' b', γ t 14 = γ t0 14 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 1 2 t ht t0 ht0]
  have h15_const : ∀ t ∈ Ioo a' b', γ t 15 = γ t0 15 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 1 3 t ht t0 ht0]
  have h16_const : ∀ t ∈ Ioo a' b', γ t 16 = γ t0 16 := fun t ht => by
    dsimp [γ, jetCurveC, jetStateC]; rw [hdist 2 3 t ht t0 ht0]
  have hr0_pos : 0 < γ t0 0 := by
    dsimp [γ, jetCurveC, jetStateC]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hSol.collisionFree t0 (hsub ht0)).ne (by decide)))
  -- Rotating-frame positions `1, 2, 3, 4` are constant on `Ioo a' b'`:
  have hpos_rel : ∀ t ∈ Ioo a' b',
      (γ t 1 - γ t 0) ^ 2 + (γ t 2) ^ 2 = ‖z t 1 - z t 0‖ ^ 2 ∧
      (γ t 1) ^ 2 + (γ t 2) ^ 2 = ‖z t 1 - z t 3‖ ^ 2 ∧
      (γ t 3 - γ t 0) ^ 2 + (γ t 4) ^ 2 = ‖z t 2 - z t 0‖ ^ 2 ∧
      (γ t 3) ^ 2 + (γ t 4) ^ 2 = ‖z t 2 - z t 3‖ ^ 2 := by
    intro t ht
    have hne03 : z t 0 ≠ z t 3 := (hSol.collisionFree t (hsub ht)).ne (by decide)
    have hnorm_u : dotC (jetFrameAxis (z t)) (jetFrameAxis (z t)) = 1 := by
      rw [dotC_self_eq_norm_sq]
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne03)
      unfold jetFrameAxis
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', one_pow]
    have h0_dot : γ t 0 = dotC (jetFrameAxis (z t)) (z t 0 - z t 3) := by
      dsimp [γ, jetCurveC, jetStateC, jetFrameAxis]
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne03)
      have hd : dotC ((((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (z t 0 - z t 3)) (z t 0 - z t 3) =
          (‖z t 0 - z t 3‖)⁻¹ * dotC (z t 0 - z t 3) (z t 0 - z t 3) := by
        unfold dotC; simp; ring
      rw [hd, dotC_self_eq_norm_sq]; field_simp [hpos.ne']
    have h0_wedge : (0 : ℝ) = wedgeC (jetFrameAxis (z t)) (z t 0 - z t 3) := by
      dsimp [jetFrameAxis]; unfold wedgeC; simp; ring
    have hpair : ∀ v1 v2 : ℂ,
        (dotC (jetFrameAxis (z t)) v1 - dotC (jetFrameAxis (z t)) v2) ^ 2 +
          (wedgeC (jetFrameAxis (z t)) v1 - wedgeC (jetFrameAxis (z t)) v2) ^ 2 =
        ‖v1 - v2‖ ^ 2 := fun v1 v2 => by
      have hd : dotC (jetFrameAxis (z t)) v1 - dotC (jetFrameAxis (z t)) v2 =
          dotC (jetFrameAxis (z t)) (v1 - v2) := by unfold dotC; simp; ring
      have hw : wedgeC (jetFrameAxis (z t)) v1 - wedgeC (jetFrameAxis (z t)) v2 =
          wedgeC (jetFrameAxis (z t)) (v1 - v2) := by unfold wedgeC; simp; ring
      have hsw : (dotC (jetFrameAxis (z t)) (v1 - v2)) ^ 2 +
          (wedgeC (jetFrameAxis (z t)) (v1 - v2)) ^ 2 =
          dotC (jetFrameAxis (z t)) (jetFrameAxis (z t)) * dotC (v1 - v2) (v1 - v2) := by
        unfold dotC wedgeC; ring
      rw [hd, hw, hsw, hnorm_u, one_mul, dotC_self_eq_norm_sq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hp := hpair (z t 1 - z t 3) (z t 0 - z t 3)
      rw [← h0_dot, ← h0_wedge, sub_zero] at hp
      simpa [γ, jetCurveC, jetStateC, show (z t 1 - z t 3) - (z t 0 - z t 3) = z t 1 - z t 0 by ring] using hp
    · have hp := hpair (z t 1 - z t 3) 0
      simpa [γ, jetCurveC, jetStateC, dotC, wedgeC] using hp
    · have hp := hpair (z t 2 - z t 3) (z t 0 - z t 3)
      rw [← h0_dot, ← h0_wedge, sub_zero] at hp
      simpa [γ, jetCurveC, jetStateC, show (z t 2 - z t 3) - (z t 0 - z t 3) = z t 2 - z t 0 by ring] using hp
    · have hp := hpair (z t 2 - z t 3) 0
      simpa [γ, jetCurveC, jetStateC, dotC, wedgeC] using hp
  have h1_const : ∀ t ∈ Ioo a' b', γ t 1 = γ t0 1 := by
    intro t ht
    obtain ⟨ha1, hb1, _, _⟩ := hpos_rel t ht
    obtain ⟨ha0, hb0, _, _⟩ := hpos_rel t0 ht0
    rw [h0_const t ht, hdist 0 1 t ht t0 ht0] at ha1
    rw [hdist 3 1 t ht t0 ht0] at hb1
    have hlin : 2 * γ t0 0 * (γ t 1 - γ t0 1) = 0 := by linear_combination -ha1 + hb1 + ha0 - hb0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by positivity))
  have h2_const : ∀ t ∈ Ioo a' b', γ t 2 = γ t0 2 := by
    refine fun t ht => const_on_Ioo_of_sq_const (hγ_cont 2)
      (c := ‖z t0 1 - z t0 3‖ ^ 2 - (γ t0 1) ^ 2) (fun s hs => ?_) t ht t0 ht0
    obtain ⟨_, hb_s, _, _⟩ := hpos_rel s hs
    rw [h1_const s hs, hdist 3 1 s hs t0 ht0] at hb_s
    linarith
  have h3_const : ∀ t ∈ Ioo a' b', γ t 3 = γ t0 3 := by
    intro t ht
    obtain ⟨_, _, ha1, hb1⟩ := hpos_rel t ht
    obtain ⟨_, _, ha0, hb0⟩ := hpos_rel t0 ht0
    rw [h0_const t ht, hdist 0 2 t ht t0 ht0] at ha1
    rw [hdist 3 2 t ht t0 ht0] at hb1
    have hlin : 2 * γ t0 0 * (γ t 3 - γ t0 3) = 0 := by linear_combination -ha1 + hb1 + ha0 - hb0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by positivity))
  have h4_const : ∀ t ∈ Ioo a' b', γ t 4 = γ t0 4 := by
    refine fun t ht => const_on_Ioo_of_sq_const (hγ_cont 4)
      (c := ‖z t0 2 - z t0 3‖ ^ 2 - (γ t0 3) ^ 2) (fun s hs => ?_) t ht t0 ht0
    obtain ⟨_, _, _, hb_s⟩ := hpos_rel s hs
    rw [h3_const s hs, hdist 3 2 s hs t0 ht0] at hb_s
    linarith
  -- Differentiating `0..4` expresses `5..10` in terms of `Ω(t) = γ t 13 * γ t 6`:
  have h5_zero : ∀ t ∈ Ioo a' b', γ t 5 = 0 := fun t ht => by
    have hd := hderiv_zero_of_const h0_const t ht
    simpa [jetFlow17] using hd
  have h13_r0 : γ t0 13 * γ t0 0 = 1 := by
    dsimp [γ, jetCurveC, jetStateC]
    rw [norm_sub_rev (z t0 3) (z t0 0)]
    exact inv_mul_cancel₀ hr0_pos.ne'
  have hvel_omega : ∀ t ∈ Ioo a' b',
      let ω := γ t0 13 * γ t 6
      γ t 6 = ω * γ t0 0 ∧
      γ t 7 = -ω * γ t0 2 ∧
      γ t 8 = ω * γ t0 1 ∧
      γ t 9 = -ω * γ t0 4 ∧
      γ t 10 = ω * γ t0 3 := by
    intro t ht ω
    have hd1 := hderiv_zero_of_const h1_const t ht
    have hd2 := hderiv_zero_of_const h2_const t ht
    have hd3 := hderiv_zero_of_const h3_const t ht
    have hd4 := hderiv_zero_of_const h4_const t ht
    simp only [jetFlow17, jetOmega, map_add, map_sub, map_mul, MvPolynomial.aeval_X,
      h13_const t ht, h1_const t ht, h2_const t ht, h3_const t ht, h4_const t ht] at hd1 hd2 hd3 hd4
    refine ⟨by dsimp [ω]; linear_combination -γ t 6 * h13_r0,
      by dsimp [ω]; linarith, by dsimp [ω]; linarith,
      by dsimp [ω]; linarith, by dsimp [ω]; linarith⟩
  -- `jetKineticSum6 = 4 * jetPotential6` forces `(γ t 6)²` (hence `γ t 6..10`) to be constant!
  have hU_const_sub : ∀ t ∈ Ioo a' b',
      MvPolynomial.aeval (γ t) jetPotential6 = MvPolynomial.aeval (γ t0) jetPotential6 := by
    intro t ht
    unfold jetPotential6
    simp only [map_add, MvPolynomial.aeval_X, h11_const t ht, h12_const t ht, h13_const t ht,
      h14_const t ht, h15_const t ht, h16_const t ht]
  obtain ⟨_, hI17, _, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  have hI0_sum :
      (γ t0 1 - γ t0 0) ^ 2 + (γ t0 2) ^ 2 +
      ((γ t0 3 - γ t0 0) ^ 2 + (γ t0 4) ^ 2) +
      (γ t0 0) ^ 2 +
      ((γ t0 3 - γ t0 1) ^ 2 + (γ t0 4 - γ t0 2) ^ 2) +
      ((γ t0 1) ^ 2 + (γ t0 2) ^ 2) +
      ((γ t0 3) ^ 2 + (γ t0 4) ^ 2) = 4 := by
    have h0 := hI17 t0 (hsub ht0)
    unfold jetInertia17 at h0
    rw [Fin.sum_univ_six] at h0
    simp only [jetPos1, jetPos2, sqDistPair, Matrix.cons_val, map_sub, map_add, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_zero] at h0
    change _ = (4 : ℝ)
    linarith
  have h6_sq_const : ∀ t ∈ Ioo a' b',
      (γ t 6) ^ 2 = (γ t0 0) ^ 2 * MvPolynomial.aeval (γ t0) jetPotential6 := by
    intro t ht
    have hk : MvPolynomial.aeval (γ t) jetKineticSum6 =
        4 * MvPolynomial.aeval (γ t) jetPotential6 := hKT t (hsub ht)
    rw [hU_const_sub t ht] at hk
    unfold jetKineticSum6 at hk
    rw [Fin.sum_univ_six] at hk
    obtain ⟨hv6, hv7, hv8, hv9, hv10⟩ := hvel_omega t ht
    generalize hω : γ t0 13 * γ t 6 = ω at hv6 hv7 hv8 hv9 hv10
    simp only [jetVel1, jetVel2, sqDistPair, Matrix.cons_val, map_add, map_sub, map_pow, MvPolynomial.aeval_X,
      map_zero] at hk
    rw [h5_zero t ht, hv6, hv7, hv8, hv9, hv10] at hk
    have hfac : 4 * ω ^ 2 = 4 * MvPolynomial.aeval (γ t0) jetPotential6 := by
      linear_combination hk - ω ^ 2 * hI0_sum
    have hω_sq : (γ t0 13 * γ t 6) ^ 2 = MvPolynomial.aeval (γ t0) jetPotential6 := by
      rw [hω]; linarith
    calc (γ t 6) ^ 2 = (γ t0 0 * (γ t0 13 * γ t 6)) ^ 2 := by
            congr 1; linear_combination -γ t 6 * h13_r0
      _ = (γ t0 0) ^ 2 * (γ t0 13 * γ t 6) ^ 2 := by ring
      _ = (γ t0 0) ^ 2 * MvPolynomial.aeval (γ t0) jetPotential6 := by rw [hω_sq]
  have h6_const : ∀ t ∈ Ioo a' b', γ t 6 = γ t0 6 :=
    fun t ht => const_on_Ioo_of_sq_const (hγ_cont 6) h6_sq_const t ht t0 ht0
  have h5_const : ∀ t ∈ Ioo a' b', γ t 5 = γ t0 5 := fun t ht => by
    rw [h5_zero t ht, h5_zero t0 ht0]
  have h7_const : ∀ t ∈ Ioo a' b', γ t 7 = γ t0 7 := fun t ht => by
    rw [(hvel_omega t ht).2.1, (hvel_omega t0 ht0).2.1, h6_const t ht]
  have h8_const : ∀ t ∈ Ioo a' b', γ t 8 = γ t0 8 := fun t ht => by
    rw [(hvel_omega t ht).2.2.1, (hvel_omega t0 ht0).2.2.1, h6_const t ht]
  have h9_const : ∀ t ∈ Ioo a' b', γ t 9 = γ t0 9 := fun t ht => by
    rw [(hvel_omega t ht).2.2.2.1, (hvel_omega t0 ht0).2.2.2.1, h6_const t ht]
  have h10_const : ∀ t ∈ Ioo a' b', γ t 10 = γ t0 10 := fun t ht => by
    rw [(hvel_omega t ht).2.2.2.2, (hvel_omega t0 ht0).2.2.2.2, h6_const t ht]
  refine ⟨t0, ht0, fun k => ?_⟩
  fin_cases k
  · exact hderiv_zero_of_const h0_const t0 ht0
  · exact hderiv_zero_of_const h1_const t0 ht0
  · exact hderiv_zero_of_const h2_const t0 ht0
  · exact hderiv_zero_of_const h3_const t0 ht0
  · exact hderiv_zero_of_const h4_const t0 ht0
  · exact hderiv_zero_of_const h5_const t0 ht0
  · exact hderiv_zero_of_const h6_const t0 ht0
  · exact hderiv_zero_of_const h7_const t0 ht0
  · exact hderiv_zero_of_const h8_const t0 ht0
  · exact hderiv_zero_of_const h9_const t0 ht0
  · exact hderiv_zero_of_const h10_const t0 ht0
  · exact hderiv_zero_of_const h11_const t0 ht0
  · exact hderiv_zero_of_const h12_const t0 ht0
  · exact hderiv_zero_of_const h13_const t0 ht0
  · exact hderiv_zero_of_const h14_const t0 ht0
  · exact hderiv_zero_of_const h15_const t0 ht0
  · exact hderiv_zero_of_const h16_const t0 ht0

/-- **Grönwall Subinterval Rigidity (`0 sorry`):**
If a centered unit-inertia `Fin 4` Newtonian trajectory `(z, w)` on `Ioo a b` has
`sqDistZariskiDim a' b' z ≤ 0` on any nonempty subinterval `Ioo a' b' ⊆ Ioo a b`, then
`sqDistZariskiDim a b z ≤ 0` globally on `Ioo a b`. -/
theorem sqDistZariskiDim_le_zero_of_subinterval
    {a b a' b' : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b)
    (hdim' : sqDistZariskiDim a' b' z ≤ 0) :
    sqDistZariskiDim a b z ≤ 0 := by
  have hsub : Ioo a' b' ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hSol' : IsNewtonianSolutionC 1 m4 a' b' z w :=
    { hab := hab'
      hG := hSol.hG
      hm := hSol.hm
      collisionFree := fun t ht => hSol.collisionFree t (hsub ht)
      hasDeriv_pos := fun t ht => hSol.hasDeriv_pos t (hsub ht)
      hasDeriv_vel := fun t ht => hSol.hasDeriv_vel t (hsub ht) }
  have hdist' : ∀ (i j : Fin 4), ∀ s ∈ Set.Ioo a' b', ∀ t ∈ Set.Ioo a' b',
      ‖z s j - z s i‖ = ‖z t j - z t i‖ := by
    obtain ⟨r, hr⟩ := sqDistZariskiDim_le_zero_imp_constant_distances hSol' hdim'
    intro i j s hs t ht
    rw [hr s hs i j, hr t ht i j]
  obtain ⟨t0, ht0', hV0⟩ :=
    jetCurveC_deriv_zero_of_constant_distances hSol hcent hI ha hab' hb hdist'
  have ht0 : t0 ∈ Ioo a b := hsub ht0'
  obtain ⟨hd17, _, _, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  have hγ_all : ∀ t ∈ Ioo a b, jetCurveC z w t = jetCurveC z w t0 :=
    pi_poly_eq_const_of_deriv_eq_on_Ioo jetFlow17 hd17 ht0 hV0
  have hvec_const : ∀ t ∈ Ioo a b, sqDistVec (z t) = sqDistVec (z t0) := by
    intro t ht
    ext e
    have hpos_t : 0 < distEdge (z t) e :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((hSol.collisionFree t ht).ne (sqDistPair_fst_ne_snd e).symm))
    have hpos_0 : 0 < distEdge (z t0) e :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((hSol.collisionFree t0 ht0).ne (sqDistPair_fst_ne_snd e).symm))
    have hinv_eq : (distEdge (z t) e)⁻¹ = (distEdge (z t0) e)⁻¹ := by
      fin_cases e
      · exact congrFun (hγ_all t ht) 11
      · exact congrFun (hγ_all t ht) 12
      · exact congrFun (hγ_all t ht) 13
      · exact congrFun (hγ_all t ht) 14
      · exact congrFun (hγ_all t ht) 15
      · exact congrFun (hγ_all t ht) 16
    have hd_eq : distEdge (z t) e = distEdge (z t0) e := inv_injective hinv_eq
    dsimp [sqDistVec_apply]
    rw [hd_eq]
  -- Then `ℂ[X₀..X₅] ⧸ sqDistVanishingIdeal a b z ≃+* ℂ`, which has Krull dimension `0 ≤ 0`!
  let J := sqDistVanishingIdeal a b z
  have hker_le : RingHom.ker (MvPolynomial.aeval (sqDistVec (z t0))).toRingHom ≤ J := by
    intro F hF
    dsimp only [J]
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [Function.comp_apply]
    rw [hvec_const t ht]
    exact hF
  have hC_surj : Function.Surjective (algebraMap ℂ (MvPolynomial (Fin 6) ℂ ⧸ J)) := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨F, rfl⟩
    refine ⟨MvPolynomial.aeval (sqDistVec (z t0)) F, ?_⟩
    change Ideal.Quotient.mk J (MvPolynomial.C (MvPolynomial.aeval (sqDistVec (z t0)) F)) =
      Ideal.Quotient.mk J F
    rw [Ideal.Quotient.eq]
    apply hker_le
    change MvPolynomial.aeval (sqDistVec (z t0))
        (MvPolynomial.C (MvPolynomial.aeval (sqDistVec (z t0)) F) - F) = 0
    simp
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 6) ℂ) ∈ J := htop ▸ Submodule.mem_top
    dsimp only [J] at h1
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at h1
    have h10 := h1 (sqDistVec (z t0)) ⟨t0, ht0, rfl⟩
    simp at h10
  have : Nontrivial (MvPolynomial (Fin 6) ℂ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  have hC_inj : Function.Injective (algebraMap ℂ (MvPolynomial (Fin 6) ℂ ⧸ J)) :=
    (algebraMap ℂ _).injective
  let eC : ℂ ≃+* (MvPolynomial (Fin 6) ℂ ⧸ J) :=
    RingEquiv.ofBijective (algebraMap ℂ _) ⟨hC_inj, hC_surj⟩
  rw [sqDistZariskiDim, ← ringKrullDim_eq_of_ringEquiv eC, ringKrullDim_eq_zero_of_field]

/-! ## 2. Noetherian Subinterval Stabilization & Prime Differential Phase Ideal (`0 sorry`) -/

noncomputable def jetCurveCC (z w : ℝ → Fin 4 → ℂ) (t : ℝ) : Fin 17 → ℂ :=
  fun k => ((jetCurveC z w t k : ℝ) : ℂ)

noncomputable def polyLieDerivC {m : ℕ} (V : Fin m → MvPolynomial (Fin m) ℂ)
    (P : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℂ :=
  ∑ k : Fin m, MvPolynomial.pderiv k P * V k

lemma hasDerivAt_aeval_mvPolyC {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    {γ : ℝ → Fin m → ℂ} {γ' : Fin m → ℂ} {t : ℝ}
    (hd : ∀ k : Fin m, HasDerivAt (fun s => γ s k) (γ' k) t) :
    HasDerivAt (fun s => MvPolynomial.aeval (γ s) P)
      (∑ k : Fin m, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k P) * γ' k) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun s => MvPolynomial.aeval (γ s) (MvPolynomial.C c)) = fun _ => c :=
      funext fun _ => by simp
    rw [hfn]
    have hdv : (∑ k : Fin m,
        MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.C c)) * γ' k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [MvPolynomial.pderiv_C, map_zero, zero_mul]
    rw [hdv]
    exact hasDerivAt_const t c
  | add p q ihp ihq =>
    have hsum := ihp.add ihq
    change HasDerivAt (fun s => MvPolynomial.aeval (γ s) p + MvPolynomial.aeval (γ s) q) _ t at hsum
    have hfn : (fun s => MvPolynomial.aeval (γ s) p + MvPolynomial.aeval (γ s) q) =
        fun s => MvPolynomial.aeval (γ s) (p + q) :=
      funext fun _ => (map_add _ p q).symm
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p i ihp =>
    have hprod := ihp.mul (hd i)
    change HasDerivAt (fun s => MvPolynomial.aeval (γ s) p * γ s i) _ t at hprod
    have hfn : (fun s => MvPolynomial.aeval (γ s) p * γ s i) =
        fun s => MvPolynomial.aeval (γ s) (p * MvPolynomial.X i) :=
      funext fun _ => by simp
    rw [hfn] at hprod
    refine hprod.congr_deriv ?_
    simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul]
    rw [Finset.sum_add_distrib]
    have h2 : (∑ k : Fin m,
        MvPolynomial.aeval (γ t) p *
          MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin m) ℂ)) * γ' k) =
        MvPolynomial.aeval (γ t) p * γ' i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hp0 : MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) = 0 := by
          rw [MvPolynomial.pderiv_X]; simp [hki.symm]
        rw [hp0, map_zero, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [MvPolynomial.aeval_X]
    calc (∑ k : Fin m, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ' k) * γ t i +
            MvPolynomial.aeval (γ t) p * γ' i
        = (∑ k : Fin m, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ t i * γ' k) +
            (∑ k : Fin m,
              MvPolynomial.aeval (γ t) p *
                MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin m) ℂ)) * γ' k) := by
          rw [h2, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := rfl

lemma hasDerivAt_jetCurveCC
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    ∀ t ∈ Ioo a b, ∀ k : Fin 17,
      HasDerivAt (fun s => jetCurveCC z w s k)
        (MvPolynomial.aeval (jetCurveCC z w t) (jetFlow17C k)) t := by
  obtain ⟨hd17, _, _, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  intro t ht k
  have hd_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd17 t ht k)
  dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hd_c
  refine hd_c.congr_deriv ?_
  unfold jetFlow17C jetCurveCC
  have hmap_ev : ∀ P : MvPolynomial (Fin 17) ℝ,
      MvPolynomial.aeval (fun i => ((jetCurveC z w t i : ℝ) : ℂ))
          (MvPolynomial.map (algebraMap ℝ ℂ) P) =
        ((MvPolynomial.aeval (jetCurveC z w t) P : ℝ) : ℂ) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ihp => simp [map_mul, ihp]
  exact (hmap_ev (jetFlow17 k)).symm

noncomputable def jetVanishingIdeal17 (a b : ℝ) (z w : ℝ → Fin 4 → ℂ) :
    Ideal (MvPolynomial (Fin 17) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (jetCurveCC z w '' Ioo a b)

private lemma continuous_aeval_mvPolyC {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    Continuous (fun x : Fin m → ℂ => MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : (fun x : Fin m → ℂ => MvPolynomial.aeval x (MvPolynomial.C c)) = fun _ => c :=
      funext fun _ => by simp
    rw [h]; exact continuous_const
  | add p q ihp ihq =>
    have h : (fun x : Fin m → ℂ => MvPolynomial.aeval x (p + q)) =
        fun x => MvPolynomial.aeval x p + MvPolynomial.aeval x q :=
      funext fun _ => map_add _ p q
    rw [h]; exact ihp.add ihq
  | mul_X p i ihp =>
    have h : (fun x : Fin m → ℂ => MvPolynomial.aeval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.aeval x p * x i :=
      funext fun _ => by simp
    rw [h]; exact ihp.mul (continuous_apply i)

/-- **Noetherian Open-Subinterval Prime Differential Phase Stabilization (`0 sorry`):**
There exists a nonempty open subinterval `Ioo a_* b_* ⊆ Ioo a b` on which
`P₁₇ = jetVanishingIdeal17 a_* b_* z w` is maximal among open subintervals, **prime**, closed
under `polyLieDerivC jetFlow17C`, and satisfies `1 ≤ sqDistZariskiDim a_* b_* z ≤ sqDistZariskiDim a b z`
whenever `1 ≤ sqDistZariskiDim a b z`. -/
theorem exists_prime_diff_jetVanishingIdeal
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    ∃ (a_s b_s : ℝ),
      a ≤ a_s ∧ a_s < b_s ∧ b_s ≤ b ∧
      (jetVanishingIdeal17 a_s b_s z w).IsPrime ∧
      (∀ F ∈ jetVanishingIdeal17 a_s b_s z w,
        polyLieDerivC jetFlow17C F ∈ jetVanishingIdeal17 a_s b_s z w) ∧
      (∀ (a'' b'' : ℝ), a_s ≤ a'' → a'' < b'' → b'' ≤ b_s →
        jetVanishingIdeal17 a'' b'' z w = jetVanishingIdeal17 a_s b_s z w) ∧
      sqDistZariskiDim a_s b_s z ≤ sqDistZariskiDim a b z ∧
      (¬(sqDistZariskiDim a b z ≤ 0) → ¬(sqDistZariskiDim a_s b_s z ≤ 0)) := by
  let S_id : Set (Ideal (MvPolynomial (Fin 17) ℂ)) :=
    { I | ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ I = jetVanishingIdeal17 a' b' z w }
  have hS_ne : S_id.Nonempty :=
    ⟨jetVanishingIdeal17 a b z w, a, b, le_rfl, hSol.hab, le_rfl, rfl⟩
  have hNoeth : IsNoetherian (MvPolynomial (Fin 17) ℂ) (MvPolynomial (Fin 17) ℂ) :=
    inferInstance
  obtain ⟨P17, ⟨a_s, b_s, ha_s, hab_s, hb_s, rfl⟩, hP_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr hNoeth) S_id hS_ne
  have hsub_ab : Ioo a_s b_s ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt ha_s ht.1, lt_of_lt_of_le ht.2 hb_s⟩
  have hstab : ∀ (a'' b'' : ℝ), a_s ≤ a'' → a'' < b'' → b'' ≤ b_s →
      jetVanishingIdeal17 a'' b'' z w = jetVanishingIdeal17 a_s b_s z w := by
    intro a'' b'' ha'' hab'' hb''
    have hle : jetVanishingIdeal17 a_s b_s z w ≤ jetVanishingIdeal17 a'' b'' z w := by
      intro F hF
      rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff] at hF ⊢
      rintro _ ⟨t, ht, rfl⟩
      exact hF _ ⟨t, ⟨lt_of_le_of_lt ha'' ht.1, lt_of_lt_of_le ht.2 hb''⟩, rfl⟩
    have hmem'' : jetVanishingIdeal17 a'' b'' z w ∈ S_id :=
      ⟨a'', b'', le_trans ha_s ha'', hab'', le_trans hb'' hb_s, rfl⟩
    exact (eq_of_le_of_not_lt hle (hP_max _ hmem'')).symm
  have hdCC := hasDerivAt_jetCurveCC hSol hcent hI
  -- 1. Primality of `jetVanishingIdeal17 a_s b_s z w`:
  have hPrime : (jetVanishingIdeal17 a_s b_s z w).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, fun {F G} hFG => ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin 17) ℂ) ∈ jetVanishingIdeal17 a_s b_s z w :=
        htop ▸ Submodule.mem_top
      rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff] at h1
      let t0 := (a_s + b_s) / 2
      have ht0 : t0 ∈ Ioo a_s b_s := ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
      have h10 := h1 (jetCurveCC z w t0) ⟨t0, ht0, rfl⟩
      simp at h10
    · by_cases hF : F ∈ jetVanishingIdeal17 a_s b_s z w
      · exact Or.inl hF
      · right
        rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff] at hF
        push Not at hF
        rcases hF with ⟨_, ⟨t1, ht1, rfl⟩, hFt1⟩
        have hcont_γ : ContinuousOn (jetCurveCC z w) (Ioo a_s b_s) :=
          continuousOn_pi.mpr fun k t ht =>
            (hdCC t (hsub_ab ht) k).continuousAt.continuousWithinAt
        have hcont_F : ContinuousOn (fun t => MvPolynomial.aeval (jetCurveCC z w t) F) (Ioo a_s b_s) :=
          (continuous_aeval_mvPolyC F).comp_continuousOn hcont_γ
        have hnhds : ∀ᶠ t in nhds t1,
            t ∈ Ioo a_s b_s ∧ MvPolynomial.aeval (jetCurveCC z w t) F ≠ 0 := by
          have h1 : Ioo a_s b_s ∈ nhds t1 := isOpen_Ioo.mem_nhds ht1
          have h2 : ∀ᶠ t in nhds t1, MvPolynomial.aeval (jetCurveCC z w t) F ≠ 0 :=
            (hcont_F.continuousAt h1).eventually_ne hFt1
          exact Filter.eventually_mem_set.mpr h1 |>.and h2
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
        let a'' := max a_s (t1 - δ / 2)
        let b'' := min b_s (t1 + δ / 2)
        have ha'' : a_s ≤ a'' := le_max_left _ _
        have hb'' : b'' ≤ b_s := min_le_left _ _
        have hab'' : a'' < b'' := by
          dsimp [a'', b'']
          rw [lt_min_iff, max_lt_iff, max_lt_iff]
          exact ⟨⟨hab_s, by linarith [ht1.2]⟩, ⟨by linarith [ht1.1], by linarith⟩⟩
        have hG_sub : G ∈ jetVanishingIdeal17 a'' b'' z w := by
          rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff]
          rintro _ ⟨t, ht, rfl⟩
          have ht_dist : dist t t1 < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : t1 - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
            have h2 : t < t1 + δ / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
            constructor <;> linarith
          obtain ⟨ht_as, hFt_ne⟩ := hball ht_dist
          rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff] at hFG
          have hprod0 := hFG (jetCurveCC z w t) ⟨t, ht_as, rfl⟩
          rw [map_mul] at hprod0
          exact (mul_eq_zero.mp hprod0).resolve_left hFt_ne
        rwa [hstab a'' b'' ha'' hab'' hb''] at hG_sub
  -- 2. Differential closure under `polyLieDerivC jetFlow17C`:
  have hDiff : ∀ F ∈ jetVanishingIdeal17 a_s b_s z w,
      polyLieDerivC jetFlow17C F ∈ jetVanishingIdeal17 a_s b_s z w := by
    intro F hF
    rw [jetVanishingIdeal17, MvPolynomial.mem_vanishingIdeal_iff] at hF ⊢
    rintro _ ⟨t, ht, rfl⟩
    have hd_ev := hasDerivAt_aeval_mvPolyC F (fun k => hdCC t (hsub_ab ht) k)
    have hzero_ev : (fun s => MvPolynomial.aeval (jetCurveCC z w s) F) =ᶠ[nhds t] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo a_s b_s, isOpen_Ioo.mem_nhds ht, fun s hs => hF _ ⟨s, hs, rfl⟩⟩
    have hd0 := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hzero_ev
    have heq0 := hd_ev.unique hd0
    unfold polyLieDerivC
    simp only [map_sum, map_mul]
    exact heq0
  -- 3. `sqDistZariskiDim` monotonicity and positive preservation:
  have hId_le : sqDistVanishingIdeal a b z ≤ sqDistVanishingIdeal a_s b_s z := by
    intro P hP
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at hP ⊢
    rintro _ ⟨t, ht, rfl⟩
    exact hP _ ⟨t, hsub_ab ht, rfl⟩
  have hdim_le : sqDistZariskiDim a_s b_s z ≤ sqDistZariskiDim a b z :=
    ringKrullDim_le_of_surjective
      (Ideal.quotientMap _ (RingHom.id _) hId_le)
      (Ideal.quotientMap_surjective Function.surjective_id)
  have hpos_pres : ¬(sqDistZariskiDim a b z ≤ 0) → ¬(sqDistZariskiDim a_s b_s z ≤ 0) :=
    fun hnot hle0 => hnot (sqDistZariskiDim_le_zero_of_subinterval hSol hcent hI ha_s hab_s hb_s hle0)
  exact ⟨a_s, b_s, ha_s, hab_s, hb_s, hPrime, hDiff, hstab, hdim_le, hpos_pres⟩

/-- Polynomial Lie derivative as an honest `ℂ`-derivation on `MvPolynomial (Fin m) ℂ`. -/
noncomputable def polyLieDerivationC {m : ℕ} (V : Fin m → MvPolynomial (Fin m) ℂ) :
    Derivation ℂ (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ) where
  toFun := polyLieDerivC V
  map_add' P Q := by
    unfold polyLieDerivC
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, add_mul]
  map_smul' c P := by
    unfold polyLieDerivC
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [(MvPolynomial.pderiv k).map_smul, smul_mul_assoc]
  map_one_eq_zero' := by
    change (∑ k : Fin m, MvPolynomial.pderiv k (1 : MvPolynomial (Fin m) ℂ) * V k) = 0
    exact Finset.sum_eq_zero fun k _ => by
      rw [(MvPolynomial.pderiv k).map_one_eq_zero, zero_mul]
  leibniz' P Q := by
    change (∑ k : Fin m, MvPolynomial.pderiv k (P * Q) * V k) = _
    have hleib : ∀ k : Fin m,
        MvPolynomial.pderiv k (P * Q) =
          P * MvPolynomial.pderiv k Q + Q * MvPolynomial.pderiv k P := fun _ => by
      simp [smul_eq_mul]
    simp_rw [hleib]
    simp only [smul_eq_mul]
    calc (∑ k : Fin m, (P * MvPolynomial.pderiv k Q + Q * MvPolynomial.pderiv k P) * V k)
        = (∑ k : Fin m, P * (MvPolynomial.pderiv k Q * V k)) +
            (∑ k : Fin m, Q * (MvPolynomial.pderiv k P * V k)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = P * (∑ k : Fin m, MvPolynomial.pderiv k Q * V k) +
            Q * (∑ k : Fin m, MvPolynomial.pderiv k P * V k) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Descent of a `κ`-derivation `D : Derivation κ R R` to `R ⧸ I` when `∀ x ∈ I, D x ∈ I`. -/
noncomputable def quotientDerivation {κ R : Type*} [CommRing κ] [CommRing R] [Algebra κ R]
    (D : Derivation κ R R) (I : Ideal R) (hI : ∀ x ∈ I, D x ∈ I) :
    Derivation κ (R ⧸ I) (R ⧸ I) where
  toFun := Quotient.lift (fun r => Ideal.Quotient.mk I (D r)) fun a b hab => by
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact hI (a - b) (Ideal.Quotient.eq.mp (Quotient.sound hab))
  map_add' x y := by
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    change Ideal.Quotient.mk I (D (a + b)) = Ideal.Quotient.mk I (D a) + Ideal.Quotient.mk I (D b)
    rw [map_add, map_add]
  map_smul' c x := by
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    change Ideal.Quotient.mk I (D (c • a)) = c • Ideal.Quotient.mk I (D a)
    rw [D.map_smul]
    exact map_smul (Ideal.Quotient.mkₐ κ I) c (D a)
  map_one_eq_zero' := by
    change Ideal.Quotient.mk I (D 1) = 0
    rw [D.map_one_eq_zero, map_zero]
  leibniz' x y := by
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    change Ideal.Quotient.mk I (D (a * b)) =
      Ideal.Quotient.mk I a • Ideal.Quotient.mk I (D b) +
        Ideal.Quotient.mk I b • Ideal.Quotient.mk I (D a)
    simp only [smul_eq_mul, D.leibniz, map_add, map_mul]

@[simp]
lemma quotientDerivation_mk {κ R : Type*} [CommRing κ] [CommRing R] [Algebra κ R]
    (D : Derivation κ R R) (I : Ideal R) (hI : ∀ x ∈ I, D x ∈ I) (r : R) :
    quotientDerivation D I hI (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (D r) :=
  rfl

/-! ## 3. Complete 1D Curve Pole-Free Constant Theorem (`O_+ ∩ O_- = ℂ`, `0 sorry`) -/

/-- For any domain `O` and `f ∈ FractionRing O`, if `f` has a denominator outside every maximal
ideal `M` of `O`, then `f` lies in `O` (`⋂_{M maximal} O_M = O`). -/
theorem mem_domain_of_mem_all_maxIdeal_localizations {O L : Type*} [CommRing O] [IsDomain O]
    [Field L] [Algebra O L] [IsFractionRing O L] {f : L}
    (hloc : ∀ (M : Ideal O), M.IsMaximal →
      ∃ r s : O, s ∉ M ∧ f * algebraMap O L s = algebraMap O L r) :
    ∃ a : O, algebraMap O L a = f := by
  let J : Ideal O :=
    { carrier := { s : O | ∃ r : O, f * algebraMap O L s = algebraMap O L r }
      add_mem' := fun {s1 s2} ⟨r1, hr1⟩ ⟨r2, hr2⟩ =>
        ⟨r1 + r2, by rw [map_add, map_add, mul_add, hr1, hr2]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {s} ⟨r, hr⟩ =>
        ⟨c * r, by rw [smul_eq_mul, map_mul, map_mul, ← mul_assoc, mul_comm f, mul_assoc, hr]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne_top
    obtain ⟨M, hM_max, hJM⟩ := Ideal.exists_le_maximal J hne_top
    obtain ⟨r, s, hs_notM, hrs⟩ := hloc M hM_max
    exact hs_notM (hJM ⟨r, hrs⟩)
  have h1 : (1 : O) ∈ J := hJ_top ▸ Submodule.mem_top
  rcases h1 with ⟨a, ha⟩
  rw [map_one, mul_one] at ha
  exact ⟨a, ha.symm⟩

/-- In `K₀ = FractionRing (Polynomial ℂ)`, `ℂ[T] ∩ ℂ[T⁻¹] = ℂ` (`0 sorry`). -/
lemma poly_eq_C_of_eq_inv_poly (p q : Polynomial ℂ) :
    let K0 := FractionRing (Polynomial ℂ)
    let ι : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
    ι p = Polynomial.aeval (ι Polynomial.X)⁻¹ q →
    p = Polynomial.C (p.coeff 0) := by
  intro K0 ι hpq
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial ℂ) K0
  have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  have hιX_ne : ι Polynomial.X ≠ 0 := (map_ne_zero_iff ι hinj).mpr hX_ne
  let d := q.natDegree
  let q_rev : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ (d - k)
  have hclear : (ι Polynomial.X) ^ d * Polynomial.aeval (ι Polynomial.X)⁻¹ q = ι q_rev := by
    dsimp only [q_rev]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def]
    have hc : algebraMap ℂ K0 (q.coeff k) = ι (Polynomial.C (q.coeff k)) := rfl
    rw [hc, inv_pow, map_mul, map_pow]
    have hsplit : (ι Polynomial.X) ^ d = (ι Polynomial.X) ^ k * (ι Polynomial.X) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hsplit]
    calc (ι Polynomial.X) ^ k * (ι Polynomial.X) ^ (d - k) *
            (ι (Polynomial.C (q.coeff k)) * ((ι Polynomial.X) ^ k)⁻¹)
        = ι (Polynomial.C (q.coeff k)) *
            (((ι Polynomial.X) ^ k * ((ι Polynomial.X) ^ k)⁻¹) * (ι Polynomial.X) ^ (d - k)) := by ring
      _ = ι (Polynomial.C (q.coeff k)) * (ι Polynomial.X) ^ (d - k) := by
          rw [mul_inv_cancel₀ (pow_ne_zero k hιX_ne), one_mul]
  rw [← hpq, ← map_pow, ← map_mul] at hclear
  have hpoly_eq : Polynomial.X ^ d * p = q_rev := hinj hclear
  have hq_rev_le : q_rev.natDegree ≤ d := by
    dsimp only [q_rev]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_X_pow_le (d - k))).trans (Nat.sub_le d k)
  by_cases hp0 : p = 0
  · subst hp0; simp
  · have hdeg_mul : (Polynomial.X ^ d * p).natDegree = d + p.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero d hX_ne) hp0, Polynomial.natDegree_X_pow]
    have hp_deg0 : p.natDegree = 0 := by
      rw [hpoly_eq] at hdeg_mul
      omega
    exact Polynomial.eq_C_of_natDegree_eq_zero hp_deg0

private lemma exists_complex_eq_of_aeval_zero {L : Type*} [Field L] [Algebra ℂ L]
    {f : L} {p : Polynomial ℂ} (hp_ne : p ≠ 0) (hp0 : Polynomial.aeval f p = 0) :
    ∃ c : ℂ, f = algebraMap ℂ L c := by
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : ℂ, f = algebraMap ℂ L c from this p.natDegree p le_rfl hp_ne hp0
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq0
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq_ne hq0
    rw [Polynomial.aeval_C] at hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun hc => hq_ne (by rw [hc, map_zero])
    exact absurd hq0 ((map_ne_zero_iff (algebraMap ℂ L) (algebraMap ℂ L).injective).mpr hc_ne)
  | succ n ih =>
    intro q hdeg hq_ne hq0
    by_cases h0 : q.natDegree = 0
    · exact ih q (h0.le.trans (Nat.zero_le n)) hq_ne hq0
    · have hdeg_ne : q.degree ≠ 0 := fun hd =>
        h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q', hq_fac⟩
      have hlin_ne : (Polynomial.X - Polynomial.C r) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq_fac, h, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have hsum := Polynomial.natDegree_mul hlin_ne hq'_ne
        rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hsum
        omega
      rw [hq_fac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with hf_eq | hq'0
      · exact ⟨r, sub_eq_zero.mp hf_eq⟩
      · exact ih q' hq'_deg hq'_ne hq'0

private noncomputable def evInvK0 : Polynomial ℂ →+* FractionRing (Polynomial ℂ) :=
  (Polynomial.aeval
    (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X)⁻¹).toRingHom

private lemma evInvK0_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) : evInvK0 p ≠ 0 := by
  intro h0
  let K0 := FractionRing (Polynomial ℂ)
  let ι0 : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
  have hι0_inj : Function.Injective ι0 := IsFractionRing.injective (Polynomial ℂ) K0
  have hιX_ne : ι0 Polynomial.X ≠ 0 :=
    (map_ne_zero_iff ι0 hι0_inj).mpr Polynomial.X_ne_zero
  let d := p.natDegree
  have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  let p_rev : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (d - k)
  have hclear : (ι0 Polynomial.X) ^ d * evInvK0 p = ι0 p_rev := by
    dsimp only [p_rev, evInvK0]
    change (ι0 Polynomial.X) ^ d * Polynomial.aeval (ι0 Polynomial.X)⁻¹ p = _
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Algebra.smul_def]
    have hc : algebraMap ℂ K0 (p.coeff k) = ι0 (Polynomial.C (p.coeff k)) := rfl
    rw [hc, inv_pow, map_mul, map_pow]
    have hsplit : (ι0 Polynomial.X) ^ d = (ι0 Polynomial.X) ^ k * (ι0 Polynomial.X) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hsplit]
    calc (ι0 Polynomial.X) ^ k * (ι0 Polynomial.X) ^ (d - k) *
            (ι0 (Polynomial.C (p.coeff k)) * ((ι0 Polynomial.X) ^ k)⁻¹)
        = ι0 (Polynomial.C (p.coeff k)) *
            (((ι0 Polynomial.X) ^ k * ((ι0 Polynomial.X) ^ k)⁻¹) * (ι0 Polynomial.X) ^ (d - k)) := by ring
      _ = ι0 (Polynomial.C (p.coeff k)) * (ι0 Polynomial.X) ^ (d - k) := by
          rw [mul_inv_cancel₀ (pow_ne_zero k hιX_ne), one_mul]
  rw [h0, mul_zero] at hclear
  have hprev0 : p_rev = 0 := hι0_inj (hclear.symm.trans (map_zero ι0).symm)
  have hc0 := congrArg (fun q : Polynomial ℂ => q.coeff 0) hprev0
  dsimp only [p_rev] at hc0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single d] at hc0
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero] at hc0
    exact hlc hc0
  · intro k hk _
    have hk_lt : k < d := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.coeff_X_pow, show 0 ≠ d - k by omega]
  · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private lemma evInvK0_units (y : nonZeroDivisors (Polynomial ℂ)) :
    IsUnit (evInvK0 y.1) :=
  isUnit_iff_ne_zero.mpr (evInvK0_ne_zero y.1 (mem_nonZeroDivisors_iff_ne_zero.mp y.2))

private noncomputable def invHomK0 :
    FractionRing (Polynomial ℂ) →+* FractionRing (Polynomial ℂ) :=
  IsLocalization.lift evInvK0_units

private lemma invHomK0_apply_algebraMap (p : Polynomial ℂ) :
    invHomK0 (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) p) = evInvK0 p :=
  IsLocalization.lift_eq evInvK0_units p

private lemma invHomK0_comp_algebraMap :
    invHomK0.comp (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) = evInvK0 :=
  RingHom.ext fun p => invHomK0_apply_algebraMap p

private lemma invHomK0_involutive :
    invHomK0.comp invHomK0 = RingHom.id (FractionRing (Polynomial ℂ)) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℂ))
  rw [RingHom.comp_assoc, invHomK0_comp_algebraMap]
  apply Polynomial.ringHom_ext'
  · ext c
    change invHomK0 (evInvK0 (Polynomial.C c)) =
      algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (Polynomial.C c)
    have hc1 : evInvK0 (Polynomial.C c) =
        algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) (Polynomial.C c) := by
      dsimp [evInvK0]; simp; rfl
    rw [hc1, invHomK0_apply_algebraMap, hc1]
  · change invHomK0 (evInvK0 Polynomial.X) =
      algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X
    have hx1 : evInvK0 Polynomial.X =
        (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) Polynomial.X)⁻¹ := by
      dsimp [evInvK0]; simp
    rw [hx1, map_inv₀, invHomK0_apply_algebraMap, hx1, inv_inv]

private noncomputable def invEquivK0 :
    FractionRing (Polynomial ℂ) ≃+* FractionRing (Polynomial ℂ) :=
  { invHomK0 with
    invFun := invHomK0
    left_inv := fun x => DFunLike.congr_fun invHomK0_involutive x
    right_inv := fun x => DFunLike.congr_fun invHomK0_involutive x }

set_option linter.style.haveILetI false in
private lemma exists_poly_map_eq_of_monic_irr_dvd
    {M : Polynomial (FractionRing (Polynomial ℂ))} {Q : Polynomial (Polynomial ℂ)}
    (hQ_mon : Q.Monic) (hM_mon : M.Monic) (hM_irr : Irreducible M)
    (hM_dvd : M ∣ Q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :
    ∃ M_poly : Polynomial (Polynomial ℂ),
      M_poly.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) = M := by
  let K0 := FractionRing (Polynomial ℂ)
  let ι0 : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
  letI : Field (AdjoinRoot M) := @AdjoinRoot.instField K0 _ M ⟨hM_irr⟩
  let α : AdjoinRoot M := AdjoinRoot.root M
  have hroot_M : Polynomial.aeval α M = 0 := by
    simp [α, Polynomial.aeval_def]
  have hα_int : IsIntegral (Polynomial ℂ) α := by
    refine ⟨Q, hQ_mon, ?_⟩
    rcases hM_dvd with ⟨R_fac, hR_fac⟩
    have hQ_α : Polynomial.aeval α (Q.map ι0) = 0 := by
      rw [hR_fac, map_mul, hroot_M, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at hQ_α
  have hmin_α : minpoly K0 α = (minpoly (Polynomial ℂ) α).map ι0 :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K0 hα_int
  have hM_eq_minα : M = minpoly K0 α :=
    minpoly.eq_of_irreducible_of_monic hM_irr hroot_M hM_mon
  exact ⟨minpoly (Polynomial ℂ) α, hmin_α.symm.trans hM_eq_minα.symm⟩

/-- **Complete 1D Curve Pole-Free Constant Theorem (`O_+ ∩ O_- = ℂ`, `0 sorry`):**
Let `K₀ = FractionRing (Polynomial ℂ)` embed into a field `L` over `ℂ`, and let
`T = algebraMap (Polynomial ℂ) L Polynomial.X`. Any `f ∈ L` that is simultaneously integral over
`ℂ[T]` (`IsIntegral (Polynomial ℂ) f`) and integral over `ℂ[T⁻¹]` lies in `ℂ`! -/
theorem eq_const_of_integral_over_poly_and_inv {L : Type*} [Field L] [Algebra ℂ L]
    [Algebra (FractionRing (Polynomial ℂ)) L] [Algebra (Polynomial ℂ) L]
    [IsScalarTower ℂ (Polynomial ℂ) L]
    [IsScalarTower (Polynomial ℂ) (FractionRing (Polynomial ℂ)) L]
    {f : L}
    (hint_pos : IsIntegral (Polynomial ℂ) f)
    (hint_neg : ∃ Q : Polynomial (Polynomial ℂ),
      Q.Monic ∧
      Polynomial.eval₂
        (Polynomial.aeval (algebraMap (Polynomial ℂ) L Polynomial.X)⁻¹).toRingHom f Q = 0) :
    ∃ c : ℂ, f = algebraMap ℂ L c := by
  let K0 := FractionRing (Polynomial ℂ)
  let ι0 : Polynomial ℂ →+* K0 := algebraMap (Polynomial ℂ) K0
  have hmin_pos : minpoly K0 f = (minpoly (Polynomial ℂ) f).map ι0 :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K0 hint_pos
  rcases hint_neg with ⟨Q_neg, hQ_mon, hQ_ev0⟩
  have hdiv_K0 : minpoly K0 f ∣ Q_neg.map evInvK0 := by
    refine minpoly.dvd K0 f ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp_eq : (algebraMap K0 L).comp evInvK0 =
        (Polynomial.aeval (algebraMap (Polynomial ℂ) L Polynomial.X)⁻¹).toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext c
        change (algebraMap K0 L) (evInvK0 (Polynomial.C c)) =
          (Polynomial.aeval (algebraMap (Polynomial ℂ) L Polynomial.X)⁻¹) (Polynomial.C c)
        have hc1 : evInvK0 (Polynomial.C c) = ι0 (Polynomial.C c) := by
          dsimp [evInvK0, ι0]; simp; rfl
        rw [hc1, ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L,
            Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
            IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L]
      · change (algebraMap K0 L) (evInvK0 Polynomial.X) =
          (Polynomial.aeval (algebraMap (Polynomial ℂ) L Polynomial.X)⁻¹) Polynomial.X
        have hx1 : evInvK0 Polynomial.X = (ι0 Polynomial.X)⁻¹ := by
          dsimp [evInvK0, ι0]; simp; rfl
        rw [hx1, map_inv₀, ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K0 L,
            Polynomial.aeval_X]
    rwa [hcomp_eq]
  have hmin_K0_mon : (minpoly K0 f).Monic := minpoly.monic hint_pos.tower_top
  have hmin_K0_irr : Irreducible (minpoly K0 f) := minpoly.irreducible hint_pos.tower_top
  let M_inv : Polynomial K0 := (minpoly K0 f).map invHomK0
  have hM_mon : M_inv.Monic := hmin_K0_mon.map invHomK0
  have hM_dvd : M_inv ∣ Q_neg.map ι0 := by
    rcases hdiv_K0 with ⟨R_fac, hR_fac⟩
    refine ⟨R_fac.map invHomK0, ?_⟩
    have h1 := congrArg (Polynomial.map invHomK0) hR_fac
    rw [Polynomial.map_mul, Polynomial.map_map] at h1
    have h2 : invHomK0.comp evInvK0 = ι0 := by
      rw [← invHomK0_comp_algebraMap, ← RingHom.comp_assoc, invHomK0_involutive, RingHom.id_comp]
    rwa [h2] at h1
  have hM_irr : Irreducible M_inv := by
    have heq : (Polynomial.mapEquiv invEquivK0) (minpoly K0 f) = M_inv := by
      ext k; simp [M_inv, invEquivK0]
    rw [← heq]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv invEquivK0).toMulEquiv).mpr hmin_K0_irr
  obtain ⟨M_poly, hM_poly_eq⟩ :=
    exists_poly_map_eq_of_monic_irr_dvd hQ_mon hM_mon hM_irr hM_dvd
  have hmin_neg : minpoly K0 f = M_poly.map evInvK0 := by
    have h1 := congrArg (Polynomial.map invHomK0) hM_poly_eq
    dsimp only [M_inv] at h1
    rw [Polynomial.map_map, Polynomial.map_map, invHomK0_comp_algebraMap,
        invHomK0_involutive, Polynomial.map_id] at h1
    exact h1.symm
  let P_pos : Polynomial (Polynomial ℂ) := minpoly (Polynomial ℂ) f
  have hcoeff_C : ∀ k : ℕ, P_pos.coeff k = Polynomial.C ((P_pos.coeff k).coeff 0) := by
    intro k
    have hk := congrArg (fun R : Polynomial K0 => R.coeff k) (hmin_pos.symm.trans hmin_neg)
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hk
    exact poly_eq_C_of_eq_inv_poly (P_pos.coeff k) (M_poly.coeff k) hk
  let P0 : Polynomial ℂ := P_pos.map (Polynomial.evalRingHom 0)
  have hP0_mon : P0.Monic := (minpoly.monic hint_pos).map (Polynomial.evalRingHom 0)
  have hP0_ne : P0 ≠ 0 := hP0_mon.ne_zero
  have hP0_map : P0.map (Polynomial.C : ℂ →+* Polynomial ℂ) = P_pos := by
    apply Polynomial.ext; intro k
    dsimp only [P0]
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        ← Polynomial.coeff_zero_eq_eval_zero, ← hcoeff_C k]
  have hP0_root : Polynomial.aeval f P0 = 0 := by
    have hpos0 : Polynomial.aeval f P_pos = 0 := minpoly.aeval (Polynomial ℂ) f
    rw [← hP0_map, Polynomial.aeval_def, Polynomial.eval₂_map] at hpos0
    have hcomp_C : (algebraMap (Polynomial ℂ) L).comp Polynomial.C = algebraMap ℂ L := by
      ext c
      exact IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) L c |>.symm
    rwa [hcomp_C, ← Polynomial.aeval_def] at hpos0
  exact exists_complex_eq_of_aeval_zero hP0_ne hP0_root

/-! ## 4. DVR Formal Power-Series / Laurent Embedding & Chain Rule (`0 sorry`) -/

section DvrPowerSeries

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra


variable {κ R : Type*} [Field κ] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra κ R]

private noncomputable def dvrNext {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (x : R) : R :=
  have hmem : x - algebraMap κ R (π x) ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq, ← hπ_ker, map_sub, hπ_sec, sub_self]
  Classical.choose (Ideal.mem_span_singleton.mp hmem)

private lemma dvrNext_spec {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (x : R) :
    x = algebraMap κ R (π x) + ϖ * dvrNext hϖ π hπ_sec hπ_ker x := by
  have hmem : x - algebraMap κ R (π x) ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq, ← hπ_ker, map_sub, hπ_sec, sub_self]
  have hspec : x - algebraMap κ R (π x) = ϖ * dvrNext hϖ π hπ_sec hπ_ker x :=
    Classical.choose_spec (Ideal.mem_span_singleton.mp hmem)
  linear_combination hspec

private noncomputable def dvrRemSeq {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (x : R) : ℕ → R
  | 0 => x
  | n + 1 => dvrNext hϖ π hπ_sec hπ_ker (dvrRemSeq hϖ π hπ_sec hπ_ker x n)

private lemma dvr_taylor_decomp {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (x : R) (N : ℕ) :
    x = (∑ k ∈ Finset.range N,
          algebraMap κ R (π (dvrRemSeq hϖ π hπ_sec hπ_ker x k)) * ϖ ^ k) +
        ϖ ^ N * dvrRemSeq hϖ π hπ_sec hπ_ker x N := by
  induction N with
  | zero =>
    simp [dvrRemSeq]
  | succ N ih =>
    have hstep := dvrNext_spec hϖ π hπ_sec hπ_ker (dvrRemSeq hϖ π hπ_sec hπ_ker x N)
    conv_lhs => rw [ih, hstep]
    rw [Finset.sum_range_succ]
    dsimp only [dvrRemSeq]
    ring

private lemma dvr_poly_unique_mod_pow {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R) :
    ∀ (N : ℕ) (c d : ℕ → κ) (r s : R),
      (∑ k ∈ Finset.range N, algebraMap κ R (c k) * ϖ ^ k) + ϖ ^ N * r =
        (∑ k ∈ Finset.range N, algebraMap κ R (d k) * ϖ ^ k) + ϖ ^ N * s →
      ∀ k < N, c k = d k := by
  have hπϖ : π ϖ = 0 := (hπ_ker ϖ).mpr (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  intro N
  induction N with
  | zero =>
    intro _ _ _ _ _ k hk; omega
  | succ N ih =>
    intro c d r s heq
    have h0_eq : c 0 = d 0 := by
      have hπ_eq := congrArg π heq
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hπ_eq
      simp only [map_add, map_sum, map_mul, map_pow, hπϖ, pow_succ, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, pow_zero, mul_one, hπ_sec] at hπ_eq
      exact hπ_eq
    have hshift :
        ϖ * ((∑ k ∈ Finset.range N, algebraMap κ R (c (k + 1)) * ϖ ^ k) + ϖ ^ N * r) =
        ϖ * ((∑ k ∈ Finset.range N, algebraMap κ R (d (k + 1)) * ϖ ^ k) + ϖ ^ N * s) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
      simp only [pow_zero, mul_one, h0_eq] at heq
      have hcancel :
          (∑ k ∈ Finset.range N, algebraMap κ R (c (k + 1)) * ϖ ^ (k + 1)) + ϖ ^ (N + 1) * r =
          (∑ k ∈ Finset.range N, algebraMap κ R (d (k + 1)) * ϖ ^ (k + 1)) + ϖ ^ (N + 1) * s := by
        linear_combination heq
      calc ϖ * ((∑ k ∈ Finset.range N, algebraMap κ R (c (k + 1)) * ϖ ^ k) + ϖ ^ N * r)
          = (∑ k ∈ Finset.range N, algebraMap κ R (c (k + 1)) * ϖ ^ (k + 1)) + ϖ ^ (N + 1) * r := by
            rw [mul_add, Finset.mul_sum, pow_succ']
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
            · ring
        _ = (∑ k ∈ Finset.range N, algebraMap κ R (d (k + 1)) * ϖ ^ (k + 1)) + ϖ ^ (N + 1) * s := hcancel
        _ = ϖ * ((∑ k ∈ Finset.range N, algebraMap κ R (d (k + 1)) * ϖ ^ k) + ϖ ^ N * s) := by
            rw [mul_add, Finset.mul_sum, pow_succ']
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
            · ring
    have hnext := mul_left_cancel₀ hϖ.ne_zero hshift
    have hrec := ih (fun k => c (k + 1)) (fun k => d (k + 1)) r s hnext
    intro k hk
    cases k with
    | zero => exact h0_eq
    | succ k' => exact hrec k' (Nat.lt_of_succ_lt_succ hk)

/-- **DVR Formal Power-Series Embedding (`0 sorry`):**
Every DVR `R` with uniformizer `ϖ` and residue section `κ → R → κ` embeds injectively as a
`κ`-algebra into `PowerSeries κ` with `ϖ ↦ PowerSeries.X` and `(ψ x).order = addVal R x`. -/
noncomputable def dvrToPowerSeriesAlgHom {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R) :
    R →ₐ[κ] PowerSeries κ :=
  let cOf (x : R) (n : ℕ) : κ := π (dvrRemSeq hϖ π hπ_sec hπ_ker x n)
  have hπϖ : π ϖ = 0 := (hπ_ker ϖ).mpr (by
    rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  have hC : ∀ c : κ, PowerSeries.mk (cOf (algebraMap κ R c)) = PowerSeries.C c := by
    intro c
    ext n
    rw [PowerSeries.coeff_mk]
    have huniq := dvr_poly_unique_mod_pow hϖ π hπ_sec hπ_ker (n + 1)
      (cOf (algebraMap κ R c)) (fun k => if k = 0 then c else 0)
      (dvrRemSeq hϖ π hπ_sec hπ_ker (algebraMap κ R c) (n + 1)) 0
      (by
        rw [← dvr_taylor_decomp hϖ π hπ_sec hπ_ker (algebraMap κ R c) (n + 1),
            mul_zero, add_zero, Finset.sum_range_succ']
        simp)
      n (Nat.lt_succ_self n)
    rw [huniq, PowerSeries.coeff_C]
  { toFun := fun x => PowerSeries.mk (cOf x)
    map_one' := by
      rw [← (algebraMap κ R).map_one, hC 1, map_one]
    map_zero' := by
      rw [← (algebraMap κ R).map_zero, hC 0, map_zero]
    map_add' := fun x y => by
      ext n
      simp only [PowerSeries.coeff_mk, map_add]
      exact dvr_poly_unique_mod_pow hϖ π hπ_sec hπ_ker (n + 1)
        (cOf (x + y)) (fun k => cOf x k + cOf y k)
        (dvrRemSeq hϖ π hπ_sec hπ_ker (x + y) (n + 1))
        (dvrRemSeq hϖ π hπ_sec hπ_ker x (n + 1) + dvrRemSeq hϖ π hπ_sec hπ_ker y (n + 1))
        (by
          rw [← dvr_taylor_decomp hϖ π hπ_sec hπ_ker (x + y) (n + 1)]
          conv_lhs =>
            rw [dvr_taylor_decomp hϖ π hπ_sec hπ_ker x (n + 1),
                dvr_taylor_decomp hϖ π hπ_sec hπ_ker y (n + 1)]
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          ring)
        n (Nat.lt_succ_self n)
    map_mul' := fun x y => by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      -- Multiply the `(n+1)`-term Taylor decompositions of `x` and `y` modulo `ϖ^(n+1)`:
      have hx := dvr_taylor_decomp hϖ π hπ_sec hπ_ker x (n + 1)
      have hy := dvr_taylor_decomp hϖ π hπ_sec hπ_ker y (n + 1)
      let prodCoeff (k : ℕ) : κ :=
        ∑ p ∈ Finset.antidiagonal k, cOf x p.1 * cOf y p.2
      have hsum_split :
          (∑ i ∈ Finset.range (n + 1), algebraMap κ R (cOf x i) * ϖ ^ i) *
          (∑ j ∈ Finset.range (n + 1), algebraMap κ R (cOf y j) * ϖ ^ j) =
          (∑ k ∈ Finset.range (n + 1), algebraMap κ R (prodCoeff k) * ϖ ^ k) +
            ϖ ^ (n + 1) *
              (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
                if n + 1 ≤ i + j then
                  algebraMap κ R (cOf x i * cOf y j) * ϖ ^ (i + j - (n + 1))
                else 0) := by
        -- Group pairs `(i, j) ∈ range(n+1) × range(n+1)` by `i + j < n + 1` vs `n + 1 ≤ i + j`:
        let fTerm (i j : ℕ) : R := algebraMap κ R (cOf x i * cOf y j) * ϖ ^ (i + j)
        have h1 : (∑ i ∈ Finset.range (n + 1), algebraMap κ R (cOf x i) * ϖ ^ i) *
            (∑ j ∈ Finset.range (n + 1), algebraMap κ R (cOf y j) * ϖ ^ j) =
            ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), fTerm p.1 p.2 := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [fTerm]; rw [map_mul, pow_add]; ring
        have h2 : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              if n + 1 ≤ i + j then
                algebraMap κ R (cOf x i * cOf y j) * ϖ ^ (i + j - (n + 1))
              else 0) =
            ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2),
              algebraMap κ R (cOf x p.1 * cOf y p.2) * ϖ ^ (p.1 + p.2 - (n + 1)) := by
          rw [← Finset.sum_product', Finset.sum_filter]
        rw [h1, h2, Finset.mul_sum]
        have hhi : (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2),
              ϖ ^ (n + 1) * (algebraMap κ R (cOf x p.1 * cOf y p.2) * ϖ ^ (p.1 + p.2 - (n + 1)))) =
            ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => n + 1 ≤ p.1 + p.2),
              fTerm p.1 p.2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hge : n + 1 ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
          dsimp only [fTerm]
          calc ϖ ^ (n + 1) * (algebraMap κ R (cOf x p.1 * cOf y p.2) * ϖ ^ (p.1 + p.2 - (n + 1)))
              = algebraMap κ R (cOf x p.1 * cOf y p.2) * (ϖ ^ (n + 1) * ϖ ^ (p.1 + p.2 - (n + 1))) := by ring
            _ = algebraMap κ R (cOf x p.1 * cOf y p.2) * ϖ ^ (p.1 + p.2) := by
                rw [← pow_add, Nat.add_sub_of_le hge]
        rw [hhi]
        have hlo : (∑ k ∈ Finset.range (n + 1), algebraMap κ R (prodCoeff k) * ϖ ^ k) =
            ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => ¬(n + 1 ≤ p.1 + p.2)),
              fTerm p.1 p.2 := by
          dsimp only [prodCoeff]
          simp_rw [map_sum, Finset.sum_mul]
          have hpart : (Finset.range (n + 1)).biUnion Finset.antidiagonal =
              (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => ¬(n + 1 ≤ p.1 + p.2)) := by
            ext ⟨i, j⟩
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
              Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ⟨k, hk, rfl⟩; omega
            · intro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, by omega, rfl⟩
          have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
            intro k1 _ k2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact hne ((Finset.mem_antidiagonal.mp hp1).symm.trans (Finset.mem_antidiagonal.mp hp2))
          rw [← hpart, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.mem_antidiagonal.mp hp]
        rw [hlo]
        symm
        exact (add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not _ _ _)
      let rx := dvrRemSeq hϖ π hπ_sec hπ_ker x (n + 1)
      let ry := dvrRemSeq hϖ π hπ_sec hπ_ker y (n + 1)
      let sx := ∑ i ∈ Finset.range (n + 1), algebraMap κ R (cOf x i) * ϖ ^ i
      let sy := ∑ j ∈ Finset.range (n + 1), algebraMap κ R (cOf y j) * ϖ ^ j
      let r_rem := ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if n + 1 ≤ i + j then algebraMap κ R (cOf x i * cOf y j) * ϖ ^ (i + j - (n + 1)) else 0
      have hxy_decomp : x * y =
          (∑ k ∈ Finset.range (n + 1), algebraMap κ R (prodCoeff k) * ϖ ^ k) +
            ϖ ^ (n + 1) * (r_rem + sx * ry + rx * sy + ϖ ^ (n + 1) * rx * ry) := by
        calc x * y = (sx + ϖ ^ (n + 1) * rx) * (sy + ϖ ^ (n + 1) * ry) := by
              dsimp only [sx, sy, rx, ry]; rw [← hx, ← hy]
          _ = sx * sy + ϖ ^ (n + 1) * (sx * ry + rx * sy + ϖ ^ (n + 1) * rx * ry) := by ring
          _ = _ := by dsimp only [sx, sy, r_rem]; rw [hsum_split]; ring
      exact dvr_poly_unique_mod_pow hϖ π hπ_sec hπ_ker (n + 1)
        (cOf (x * y)) prodCoeff
        (dvrRemSeq hϖ π hπ_sec hπ_ker (x * y) (n + 1))
        (r_rem + sx * ry + rx * sy + ϖ ^ (n + 1) * rx * ry)
        (by rw [← dvr_taylor_decomp hϖ π hπ_sec hπ_ker (x * y) (n + 1), hxy_decomp])
        n (Nat.lt_succ_self n)
    commutes' := fun c => by
      rw [hC c]; rfl }

@[simp]
private lemma coeff_dvrToPowerSeriesAlgHom {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (x : R) (n : ℕ) :
    PowerSeries.coeff n (dvrToPowerSeriesAlgHom hϖ π hπ_sec hπ_ker x) =
      π (dvrRemSeq hϖ π hπ_sec hπ_ker x n) := by
  unfold dvrToPowerSeriesAlgHom
  dsimp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact PowerSeries.coeff_mk n _

lemma dvrToPowerSeriesAlgHom_uniformizer {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R) :
    dvrToPowerSeriesAlgHom hϖ π hπ_sec hπ_ker ϖ = PowerSeries.X := by
  ext n
  rw [coeff_dvrToPowerSeriesAlgHom]
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X]
    exact (hπ_ker ϖ).mpr (by rw [hϖ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self ϖ)
  · have huniq := dvr_poly_unique_mod_pow hϖ π hπ_sec hπ_ker (n + 1)
      (fun k => π (dvrRemSeq hϖ π hπ_sec hπ_ker ϖ k))
      (fun k => if k = 1 then 1 else 0)
      (dvrRemSeq hϖ π hπ_sec hπ_ker ϖ (n + 1)) 0
      (by
        rw [← dvr_taylor_decomp hϖ π hπ_sec hπ_ker ϖ (n + 1), mul_zero, add_zero]
        have h1 : 2 ≤ n + 1 := by omega
        obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + 2 := ⟨n - 1, by omega⟩
        rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
        simp)
      n (Nat.lt_succ_self n)
    rw [huniq, PowerSeries.coeff_X]

lemma dvrToPowerSeriesAlgHom_injective_and_order {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R) :
    let ψ := dvrToPowerSeriesAlgHom hϖ π hπ_sec hπ_ker
    Function.Injective ψ ∧ ∀ x : R, (ψ x).order = IsDiscreteValuationRing.addVal R x := by
  intro ψ
  have hunit_ord0 : ∀ u : Rˣ, (ψ (u : R)).order = 0 := by
    intro u
    have hcc : PowerSeries.constantCoeff (ψ (u : R)) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      dsimp only [ψ]
      rw [coeff_dvrToPowerSeriesAlgHom]
      dsimp only [dvrRemSeq]
      intro h0
      have hmem := (hπ_ker (u : R)).mp h0
      exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit hmem
    exact not_ne_iff.mp fun hne => hcc (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne)
  have hord : ∀ x : R, (ψ x).order = IsDiscreteValuationRing.addVal R x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [map_zero, PowerSeries.order_zero, IsDiscreteValuationRing.addVal_zero]
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
      rw [IsDiscreteValuationRing.addVal_def' u hϖ n, map_mul, map_pow,
          dvrToPowerSeriesAlgHom_uniformizer hϖ π hπ_sec hπ_ker,
          PowerSeries.order_mul, hunit_ord0 u, zero_add, PowerSeries.order_X_pow]
  refine ⟨?_, hord⟩
  intro x y hxy
  have hsub0 : ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  by_contra hne
  have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨n, u, hfac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ
  have ho := hord (x - y)
  rw [hsub0, PowerSeries.order_zero, hfac, IsDiscreteValuationRing.addVal_def' u hϖ n] at ho
  exact ENat.natCast_ne_top n ho.symm

/-- **Exact DVR Formal Laurent Chain Rule (`0 sorry`):**
Let `R_v` be a DVR with uniformizer `ϖ`, residue section `κ`, and fraction field `L = FractionRing R_v`
(in characteristic zero or arbitrary field `κ`), and let `D : Derivation κ L L` be a `κ`-derivation
such that `d₀ • D` preserves `R_v` for some nonzero `d₀ ∈ R_v` (automatic whenever `L` is finitely
generated over `κ(T)`!). Then the induced `κ`-algebra embedding
`ψ_L : L →ₐ[κ] FractionRing (PowerSeries κ)` satisfies:
`∀ f : L, ψ_L (D f) = ψ_L (D ϖ) * derivFracPS (ψ_L f)`. -/
theorem dvr_laurent_chain_rule {ϖ : R} (hϖ : Irreducible ϖ)
    (π : R →+* κ) (hπ_sec : ∀ c : κ, π (algebraMap κ R c) = c)
    (hπ_ker : ∀ x : R, π x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R)
    (D : Derivation κ (FractionRing R) (FractionRing R))
    {d0 : R} (hd0_ne : d0 ≠ 0)
    (hd0_map : ∀ x : R,
      ∃ y : R, algebraMap R (FractionRing R) d0 * D (algebraMap R (FractionRing R) x) =
        algebraMap R (FractionRing R) y) :
    let ψ := dvrToPowerSeriesAlgHom hϖ π hπ_sec hπ_ker
    let hψ := dvrToPowerSeriesAlgHom_injective_and_order hϖ π hπ_sec hπ_ker
    let ψFrac : FractionRing R →+* FractionRing (PowerSeries κ) :=
      IsLocalization.lift (M := nonZeroDivisors R)
        (g := (algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ))).comp ψ.toRingHom)
        (fun y => isUnit_iff_ne_zero.mpr
          ((map_ne_zero_iff (algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ)))
            (IsFractionRing.injective (PowerSeries κ) (FractionRing (PowerSeries κ)))).mpr
            ((map_ne_zero_iff ψ hψ.1).mpr (mem_nonZeroDivisors_iff_ne_zero.mp y.2))))
    ∀ f : FractionRing R,
      ψFrac (D f) = ψFrac (D (algebraMap R (FractionRing R) ϖ)) * derivFracPS (ψFrac f) := by
  intro ψ hψ ψFrac
  let ιR := algebraMap R (FractionRing R)
  let ιPS := algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ))
  have hιR_inj : Function.Injective ιR := IsFractionRing.injective R (FractionRing R)
  have hιPS_inj : Function.Injective ιPS :=
    IsFractionRing.injective (PowerSeries κ) (FractionRing (PowerSeries κ))
  have hψFrac_ι : ∀ x : R, ψFrac (ιR x) = ιPS (ψ x) := fun x =>
    IsLocalization.lift_eq _ x
  -- Build the cleared derivation `D_R : Derivation κ R R` with `ιR (D_R x) = ιR d0 * D (ιR x)`:
  choose D_R_fn hD_R_fn using hd0_map
  have hD_R : ∀ x : R, ιR d0 * D (ιR x) = ιR (D_R_fn x) := hD_R_fn
  have hιd0_ne : ιR d0 ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hd0_ne
  let D_R : Derivation κ R R :=
    { toFun := D_R_fn
      map_add' := fun x y => hιR_inj (by
        rw [map_add, ← hD_R, ← hD_R, ← hD_R, map_add, map_add, mul_add])
      map_smul' := fun c x => hιR_inj (by
        dsimp only [RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hD_R, ← hD_R]
        have hsm : D (ιR (algebraMap κ R c * x)) = algebraMap κ (FractionRing R) c * D (ιR x) := by
          have h1 : ιR (algebraMap κ R c * x) = c • ιR x := by
            rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply κ R (FractionRing R)]
          rw [h1, D.map_smul, Algebra.smul_def]
        rw [hsm, ← IsScalarTower.algebraMap_apply κ R (FractionRing R)]; ring)
      map_one_eq_zero' := hιR_inj (by
        change ιR (D_R_fn 1) = ιR 0
        rw [← hD_R 1, map_one, D.map_one_eq_zero, mul_zero, map_zero])
      leibniz' := fun x y => hιR_inj (by
        change ιR (D_R_fn (x * y)) = ιR (x • D_R_fn y + y • D_R_fn x)
        simp only [smul_eq_mul, map_add, map_mul]
        rw [← hD_R (x * y), map_mul, D.leibniz]
        simp only [smul_eq_mul]
        linear_combination ιR x * hD_R y + ιR y * hD_R x) }
  have hD_R_eq : ∀ x : R, ιR d0 * D (ιR x) = ιR (D_R x) := hD_R
  -- Prove `ψ (D_R x) = ψ (D_R ϖ) * derivPS (ψ x)` in `PowerSeries κ` by congruence mod `X^N`!
  have hchain_R : ∀ x : R, ψ (D_R x) = ψ (D_R ϖ) * derivPS (ψ x) := by
    intro x
    ext N
    rw [ ← sub_eq_zero, ← map_sub ]
    -- Show `X^(N + 1) ∣ ψ (D_R x) - ψ (D_R ϖ) * derivPS (ψ x)`!
    suffices hdvd : (PowerSeries.X : PowerSeries κ) ^ (N + 1) ∣
        ψ (D_R x) - ψ (D_R ϖ) * derivPS (ψ x) by
      rw [PowerSeries.X_pow_dvd_iff] at hdvd
      exact hdvd N (Nat.lt_succ_self N)
    let cOf (k : ℕ) : κ := π (dvrRemSeq hϖ π hπ_sec hπ_ker x k)
    let yRem : R := dvrRemSeq hϖ π hπ_sec hπ_ker x (N + 2)
    have hdecomp := dvr_taylor_decomp hϖ π hπ_sec hπ_ker x (N + 2)
    change x = (∑ k ∈ Finset.range (N + 2), algebraMap κ R (cOf k) * ϖ ^ k) + ϖ ^ (N + 2) * yRem at hdecomp
    -- Apply `D_R` to `hdecomp`:
    have hD_pow : ∀ m : ℕ, D_R (ϖ ^ m) = ((m : ℕ) : R) * ϖ ^ (m - 1) * D_R ϖ := by
      intro m
      induction m with
      | zero => simp [D_R.map_one_eq_zero]
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
          have hm1 : m' + 1 - 1 = m' := rfl
          have hm2 : m' + 1 + 1 - 1 = m' + 1 := rfl
          rw [pow_succ, D_R.leibniz, smul_eq_mul, smul_eq_mul, ih, hm1, hm2, pow_succ]
          push_cast; ring
    have hD_term : ∀ k : ℕ, D_R (algebraMap κ R (cOf k) * ϖ ^ k) =
        algebraMap κ R (cOf k) * (((k : ℕ) : R) * ϖ ^ (k - 1)) * D_R ϖ := by
      intro k
      rw [← Algebra.smul_def, D_R.map_smul, Algebra.smul_def, hD_pow k]
      ring
    have hD_x : D_R x =
        (∑ j ∈ Finset.range (N + 1),
          algebraMap κ R (((j + 1 : ℕ) : κ) * cOf (j + 1)) * ϖ ^ j) * D_R ϖ +
        ϖ ^ (N + 1) * (((N + 2 : ℕ) : R) * yRem * D_R ϖ + ϖ * D_R yRem) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, D_R.leibniz, smul_eq_mul, smul_eq_mul, hD_pow (N + 2)]
      simp_rw [hD_term]
      rw [Finset.sum_range_succ' _ (N + 1)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hsum_eq : (∑ j ∈ Finset.range (N + 1),
            algebraMap κ R (cOf (j + 1)) * (((j + 1 : ℕ) : R) * ϖ ^ (j + 1 - 1)) * D_R ϖ) =
          (∑ j ∈ Finset.range (N + 1),
            algebraMap κ R (((j + 1 : ℕ) : κ) * cOf (j + 1)) * ϖ ^ j) * D_R ϖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj1 : j + 1 - 1 = j := rfl
        rw [hj1, map_mul, map_natCast]; ring
      rw [hsum_eq]
      have hpow_sub : N + 2 - 1 = N + 1 := rfl
      rw [hpow_sub, pow_succ (ϖ : R) (N + 1)]
      ring
    have hψϖ : ψ ϖ = PowerSeries.X := dvrToPowerSeriesAlgHom_uniformizer hϖ π hπ_sec hπ_ker
    let P_trunc : PowerSeries κ :=
      ∑ j ∈ Finset.range (N + 1),
        PowerSeries.C (((j + 1 : ℕ) : κ) * cOf (j + 1)) * PowerSeries.X ^ j
    have hψ_Dx : (PowerSeries.X : PowerSeries κ) ^ (N + 1) ∣
        ψ (D_R x) - ψ (D_R ϖ) * P_trunc := by
      refine ⟨ψ (((N + 2 : ℕ) : R) * yRem * D_R ϖ + ϖ * D_R yRem), ?_⟩
      have hmap := congrArg ψ hD_x
      rw [map_add, map_mul, map_mul, map_pow, hψϖ, map_sum] at hmap
      have hsum_ψ : (∑ j ∈ Finset.range (N + 1),
            ψ (algebraMap κ R (((j + 1 : ℕ) : κ) * cOf (j + 1)) * ϖ ^ j)) = P_trunc := by
        dsimp only [P_trunc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, hψϖ, ψ.commutes]
        rfl
      rw [hsum_ψ] at hmap
      linear_combination hmap
    have hderiv_trunc : (PowerSeries.X : PowerSeries κ) ^ (N + 1) ∣
        derivPS (ψ x) - P_trunc := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, coeff_derivPS]
      have hc_ψx : PowerSeries.coeff (m + 1) (ψ x) = cOf (m + 1) :=
        coeff_dvrToPowerSeriesAlgHom hϖ π hπ_sec hπ_ker x (m + 1)
      rw [hc_ψx]
      dsimp only [P_trunc]
      rw [map_sum, Finset.sum_eq_single m]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp
      · intro j _ hjm
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [Ne.symm hjm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
    have hdiff_eq : ψ (D_R x) - ψ (D_R ϖ) * derivPS (ψ x) =
        (ψ (D_R x) - ψ (D_R ϖ) * P_trunc) - ψ (D_R ϖ) * (derivPS (ψ x) - P_trunc) := by ring
    rw [hdiff_eq]
    exact dvd_sub hψ_Dx (dvd_mul_of_dvd_right hderiv_trunc _)
  -- Lift `hchain_R` from `R` to `FractionRing R` by dividing out `d0 ≠ 0` and quotient rule!
  have hψd0_ne : ψ d0 ≠ 0 := (map_ne_zero_iff ψ hψ.1).mpr hd0_ne
  have hι_ψd0_ne : ιPS (ψ d0) ≠ 0 := (map_ne_zero_iff ιPS hιPS_inj).mpr hψd0_ne
  have hchain_ιR : ∀ x : R,
      ψFrac (D (ιR x)) = ψFrac (D (ιR ϖ)) * derivFracPS (ψFrac (ιR x)) := by
    intro x
    have hx_d0 : ιPS (ψ d0) * ψFrac (D (ιR x)) = ιPS (ψ (D_R x)) := by
      rw [← hψFrac_ι d0, ← hψFrac_ι (D_R x), ← map_mul, hD_R_eq x]
    have hϖ_d0 : ιPS (ψ d0) * ψFrac (D (ιR ϖ)) = ιPS (ψ (D_R ϖ)) := by
      rw [← hψFrac_ι d0, ← hψFrac_ι (D_R ϖ), ← map_mul, hD_R_eq ϖ]
    apply mul_left_cancel₀ hι_ψd0_ne
    have hdf : derivFracPS (ιPS (ψ x)) = ιPS (derivPS (ψ x)) :=
      fractionRingDerivation_algebraMap (derivPS (κ := κ)) (ψ x)
    rw [hx_d0, hchain_R x, map_mul, ← hϖ_d0, hψFrac_ι x, hdf]
    ring
  intro f
  obtain ⟨⟨r, s⟩, hf⟩ := IsLocalization.surj (nonZeroDivisors R) f
  dsimp only at hf
  change f * ιR (s : R) = ιR r at hf
  have hs_ne : (s : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
  have hιs_ne : ιR (s : R) ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hs_ne
  have hψs_ne : ψFrac (ιR (s : R)) ≠ 0 := by
    rw [hψFrac_ι]
    exact (map_ne_zero_iff ιPS hιPS_inj).mpr ((map_ne_zero_iff ψ hψ.1).mpr hs_ne)
  have hD_prod := congrArg D hf
  simp only [D.leibniz, smul_eq_mul] at hD_prod
  have hψ_Dprod := congrArg ψFrac hD_prod
  simp only [map_add, map_mul, hchain_ιR r, hchain_ιR (s : R)] at hψ_Dprod
  have hψ_f_mul : ψFrac f * ψFrac (ιR (s : R)) = ψFrac (ιR r) := by
    rw [← map_mul, hf]
  have hdFrac_prod := congrArg derivFracPS hψ_f_mul
  simp only [derivFracPS.leibniz, smul_eq_mul] at hdFrac_prod
  apply mul_right_cancel₀ hψs_ne
  linear_combination hψ_Dprod - ψFrac (D (ιR ϖ)) * hdFrac_prod

end DvrPowerSeries

end Saari.EqualMass
