import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Order.IntermediateValue
import SaariVerification.PolynomialFlow

/-!
A finite Lie-jet recurrence propagates a zero along a connected trajectory.
This gives the identity principle needed for vanishing ideals of polynomial
flows, without assuming that the solution has already been proved analytic.
-/
namespace SaariVerification

open scoped BigOperators Topology
open Filter

section NormBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem forward_eq_zero {f g : ℝ → E} {K a b : ℝ}
    (hfg : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ K * ‖f t‖)
    (hzero : f a = 0) (hab : a ≤ b) : f b = 0 := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := K) (ε := 0)
    (fun t ht => (hfg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hfg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [hzero] : ‖f a‖ ≤ (0 : ℝ))
    (fun t ht => by simpa only [add_zero] using hbound t ⟨ht.1, ht.2.le⟩)
    b ⟨hab, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- An ordinary differentiable curve with a continuous local bound
    on derivative divided by norm stays zero after any zero value. -/
theorem eq_zero_of_norm_deriv_le {s : Set ℝ} (hs : IsPreconnected s)
    {f g : ℝ → E} {K : ℝ → ℝ}
    (hfg : ∀ t ∈ s, HasDerivAt f (g t) t)
    (hK : ContinuousOn K s) (hbound : ∀ t ∈ s, ‖g t‖ ≤ K t * ‖f t‖)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hzero : f a = 0) : f b = 0 := by
  have bounded {c d : ℝ} (hc : c ∈ s) (hd : d ∈ s) :
      ∃ C : ℝ, ∀ t ∈ Set.Icc c d, ‖g t‖ ≤ C * ‖f t‖ := by
    have hcd := hs.ordConnected.out hc hd
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.mono hcd)
    refine ⟨C, fun t ht => (hbound t (hcd ht)).trans ?_⟩
    have hle : K t ≤ C := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC t ht)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  rcases le_total a b with hab | hba
  · obtain ⟨C, hC⟩ := bounded ha hb
    exact forward_eq_zero (fun t ht => hfg t (hs.ordConnected.out ha hb ht)) hC hzero hab
  · obtain ⟨C, hC⟩ := bounded hb ha
    let rev (t : ℝ) := a + b - t
    let fR (t : ℝ) := f (rev t)
    let gR (t : ℝ) := -g (rev t)
    have hreversal (t : ℝ) (ht : t ∈ Set.Icc b a) : rev t ∈ Set.Icc b a := by
      constructor <;> dsimp [rev] <;> linarith only [ht.1, ht.2]
    have hd (t : ℝ) (ht : t ∈ Set.Icc b a) : HasDerivAt fR (gR t) t := by
      have hrev : HasDerivAt rev (-1) t := by
        simpa [rev, id_eq] using (hasDerivAt_id t).const_sub (a + b)
      simpa only [fR, gR, Function.comp_def, neg_smul, one_smul] using
        (hfg (rev t) (hs.ordConnected.out hb ha (hreversal t ht))).scomp t hrev
    have hazero : fR b = 0 := by simpa [fR, rev] using hzero
    have he := forward_eq_zero hd
      (fun t ht => by simpa [fR, gR] using hC (rev t) (hreversal t ht)) hazero hba
    simpa [fR, rev, add_sub_cancel_left] using he

end NormBounds

noncomputable section

variable {ι : Type*} [Finite ι]

/-- If every Lie jet of a polynomial vanishes at one point of a connected
    polynomial flow, the polynomial vanishes along the whole trajectory. -/
theorem polynomial_zero_of_zero_lieJets (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {s : Set ℝ} (hs : IsPreconnected s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hzero : ∀ n, MvPolynomial.aeval (x a) (lieJet V p n) = 0) :
    MvPolynomial.aeval (x b) p = 0 := by
  obtain ⟨n, c, hrec⟩ := exists_lieJet_recurrence V p
  let z (t : ℝ) (i : Fin (n + 1)) := MvPolynomial.aeval (x t) (lieJet V p i)
  let dz (t : ℝ) (i : Fin (n + 1)) := MvPolynomial.aeval (x t) (lieJet V p (i + 1))
  let bcoef (t : ℝ) (i : Fin (n + 1)) := MvPolynomial.aeval (x t) (c i)
  let K (t : ℝ) := 1 + ∑ i, ‖bcoef t i‖
  have hfg (t : ℝ) (ht : t ∈ s) : HasDerivAt z (dz t) t :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_lieJet V x (hx t ht) p i)
  have hcont (i : Fin (n + 1)) : ContinuousOn (fun t => ‖bcoef t i‖) s :=
    fun t ht => (hasDerivAt_polynomial_along_flow V x (hx t ht) (c i)).continuousAt.norm.continuousWithinAt
  have hK : ContinuousOn K s := continuousOn_const.add (continuousOn_finset_sum _ (fun i _ => hcont i))
  have hbound (t : ℝ) : ‖dz t‖ ≤ K t * ‖z t‖ := by
    have hK₁ : 1 ≤ K t := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr ?_
    intro i
    by_cases hi : (i : ℕ) < n
    · let j : Fin (n + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
      have he : dz t i = z t j := rfl
      rw [he]
      exact (norm_le_pi_norm (z t) j).trans (le_mul_of_one_le_left (norm_nonneg _) hK₁)
    · have hn : (i : ℕ) = n := le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi)
      change ‖MvPolynomial.aeval (x t) (lieJet V p ((i : ℕ) + 1))‖ ≤ _
      rw [hn, hrec, map_sum]
      calc
        ‖∑ j, MvPolynomial.aeval (x t) (c j * lieJet V p j)‖ ≤
            ∑ j, ‖MvPolynomial.aeval (x t) (c j * lieJet V p j)‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖bcoef t j‖ * ‖z t‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z t) j) (norm_nonneg _)
        _ ≤ K t * ‖z t‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : 0 ≤ (1 : ℝ)))
            (norm_nonneg _)
  have hza : z a = 0 := funext (fun i => hzero i)
  have hzb := eq_zero_of_norm_deriv_le hs hfg hK (fun t _ => hbound t) ha hb hza
  simpa only [z, lieJet, Fin.val_zero, Function.iterate_zero_apply, Pi.zero_apply] using
    congrFun hzb (0 : Fin (n + 1))

omit [Finite ι] in
/-- Vanishing on an open time set implies that every Lie derivative
    also vanishes there. -/
theorem lieJets_zero_of_zero_on_open (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {u : Set ℝ} (hu : IsOpen u)
    (hx : ∀ t ∈ u, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) (hzero : ∀ t ∈ u, MvPolynomial.aeval (x t) p = 0) (n : ℕ) :
    ∀ t ∈ u, MvPolynomial.aeval (x t) (lieJet V p n) = 0 := by
  induction n with
  | zero => simpa only [lieJet, Function.iterate_zero_apply] using hzero
  | succ n ih =>
    intro t ht
    have hz : HasDerivAt (fun τ => MvPolynomial.aeval (x τ) (lieJet V p n)) 0 t := by
      apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hu.mem_nhds ht] with τ hτ
      exact ih τ hτ
    exact (hasDerivAt_lieJet V x (hx t ht) p n).unique hz

/-- A polynomial observable vanishing on an open subinterval vanishes on
    the entire connected polynomial trajectory. -/
theorem polynomial_zero_of_zero_on_open (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {s u : Set ℝ} (hs : IsPreconnected s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) (hu : IsOpen u) (hus : u ⊆ s)
    {a : ℝ} (ha : a ∈ u) (hzero : ∀ t ∈ u, MvPolynomial.aeval (x t) p = 0) :
    ∀ t ∈ s, MvPolynomial.aeval (x t) p = 0 := by
  intro t ht
  exact polynomial_zero_of_zero_lieJets V x hs hx p (hus ha) ht
    (fun n => lieJets_zero_of_zero_on_open V x hu (fun τ hτ => hx τ (hus hτ)) p hzero n a ha)

/-- Polynomials vanishing on the trajectory over the specified time set. -/
def polynomialFlowIdeal (x : ℝ → ι → ℂ) (s : Set ℝ) : Ideal (PhasePolynomial ι) :=
  ⨅ t : s, RingHom.ker (MvPolynomial.aeval (x t)).toRingHom

omit [Finite ι] in
theorem mem_polynomialFlowIdeal {x : ℝ → ι → ℂ} {s : Set ℝ} {p : PhasePolynomial ι} :
    p ∈ polynomialFlowIdeal x s ↔ ∀ t ∈ s, MvPolynomial.aeval (x t) p = 0 := by
  simp only [polynomialFlowIdeal, Ideal.mem_iInf, RingHom.mem_ker]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.property⟩

omit [Finite ι] in
private theorem lieDerivative_mem_polynomialFlowIdeal (V : ι → PhasePolynomial ι)
    (x : ℝ → ι → ℂ) {s : Set ℝ} (ho : IsOpen s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    {p : PhasePolynomial ι} (hp : p ∈ polynomialFlowIdeal x s) :
    lieDerivative V p ∈ polynomialFlowIdeal x s := by
  apply mem_polynomialFlowIdeal.mpr
  simpa only [lieJet, Function.iterate_one] using
    lieJets_zero_of_zero_on_open V x ho hx p (mem_polynomialFlowIdeal.mp hp) 1

/-- The Lie derivative acts on the coordinate ring of a polynomial flow. -/
def polynomialFlowDerivation (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {s : Set ℝ} (ho : IsOpen s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t) :
    Derivation ℂ (PhasePolynomial ι ⧸ polynomialFlowIdeal x s)
      (PhasePolynomial ι ⧸ polynomialFlowIdeal x s) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective ℂ (polynomialFlowIdeal x s))
    (d := lieDerivative V) (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      (lieDerivative_mem_polynomialFlowIdeal V x ho hx (Ideal.Quotient.eq_zero_iff_mem.mp hp)))

omit [Finite ι] in
theorem polynomialFlowDerivation_apply_mk (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {s : Set ℝ} (ho : IsOpen s)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t)
    (p : PhasePolynomial ι) :
    polynomialFlowDerivation V x ho hx (Ideal.Quotient.mkₐ ℂ (polynomialFlowIdeal x s) p) =
      Ideal.Quotient.mkₐ ℂ (polynomialFlowIdeal x s) (lieDerivative V p) :=
  Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective ℂ (polynomialFlowIdeal x s))
    (d := lieDerivative V) (fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      (lieDerivative_mem_polynomialFlowIdeal V x ho hx (Ideal.Quotient.eq_zero_iff_mem.mp hp))) p

/-- A polynomial flow on a nonempty connected open interval has a prime
    vanishing ideal over the complex numbers. -/
theorem polynomialFlowIdeal_isPrime (V : ι → PhasePolynomial ι) (x : ℝ → ι → ℂ)
    {s : Set ℝ} (ho : IsOpen s) (hs : IsPreconnected s) (hne : s.Nonempty)
    (hx : ∀ t ∈ s, ∀ i, HasDerivAt (fun τ => x τ i) (MvPolynomial.aeval (x t) (V i)) t) :
    (polynomialFlowIdeal x s).IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · intro ht
    obtain ⟨a, ha⟩ := hne
    have hm : (1 : PhasePolynomial ι) ∈ polynomialFlowIdeal x s :=
      ht.symm ▸ (show (1 : PhasePolynomial ι) ∈ (⊤ : Ideal (PhasePolynomial ι)) by simp)
    have hz := mem_polynomialFlowIdeal.mp hm a ha
    exact one_ne_zero ((MvPolynomial.aeval (x a)).map_one.symm.trans hz)
  · intro p r hpr
    by_cases hp : p ∈ polynomialFlowIdeal x s
    · exact Or.inl hp
    right
    have hex : ∃ a ∈ s, MvPolynomial.aeval (x a) p ≠ 0 := by
      simpa only [mem_polynomialFlowIdeal, not_forall, exists_prop] using hp
    obtain ⟨a, ha, hpa⟩ := hex
    have hpa' : ∀ᶠ t in 𝓝 a, MvPolynomial.aeval (x t) p ≠ 0 :=
      (hasDerivAt_polynomial_along_flow V x (hx a ha) p).continuousAt.eventually_ne hpa
    have hnear : ∀ᶠ t in 𝓝 a, t ∈ s := ho.mem_nhds ha
    have he : {t | t ∈ s ∧ MvPolynomial.aeval (x t) p ≠ 0} ∈ 𝓝 a := hnear.and hpa'
    obtain ⟨u, hu, huo, hau⟩ := mem_nhds_iff.mp he
    apply mem_polynomialFlowIdeal.mpr
    apply polynomial_zero_of_zero_on_open V x hs hx r huo (fun t ht => (hu ht).1) hau
    intro t ht
    have hprod := mem_polynomialFlowIdeal.mp hpr t (hu ht).1
    rw [map_mul] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (hu ht).2

end
end SaariVerification
