import SaariVerification.CompleteFlow
import SaariVerification.NewtonianPolynomialFlow

/-!
For constant inertia, the phase constraints fix the squared norms of
position and velocity and the sum of reciprocal distances. The real
phase set with nonnegative reciprocal distances is compact. Its algebraic
constraints persist along local solutions of the polynomial vector field.
-/
namespace SaariVerification.NewtonianTrajectory

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

private abbrev RealPhase (ι : Type*) := PhaseIndex ι → ℝ

private def realPhaseSet : Set (RealPhase ι) :=
  {s | (∀ p ∈ polynomialFlowIdeal q.phaseValue times,
    MvPolynomial.aeval (fun i => (s i : ℂ)) p = 0) ∧
    ∀ i j, 0 ≤ s (.inr (i, j))}

private def realPhaseAt (t : ℝ) : RealPhase ι := fun i => (q.phaseValue t i).re

private theorem cast_realPhaseAt (t : ℝ) :
    (fun i => (q.realPhaseAt t i : ℂ)) = q.phaseValue t := by
  funext i
  rcases i with ⟨k, j⟩ | ⟨j, k⟩ <;> simp [realPhaseAt, phaseValue]

private theorem realPhaseAt_mem {t : ℝ} (ht : t ∈ times) :
    q.realPhaseAt t ∈ q.realPhaseSet := by
  refine ⟨fun p hp => ?_, fun i j => ?_⟩
  rw [q.cast_realPhaseAt t]
  exact mem_polynomialFlowIdeal.mp hp t ht
  simp [realPhaseAt, phaseValue, newtonDistance, inv_nonneg.mpr (Real.sqrt_nonneg _)]

private theorem isClosed_realPhaseSet : IsClosed q.realPhaseSet := by
  let J := polynomialFlowIdeal q.phaseValue times
  have he : q.realPhaseSet =
      (⋂ p : J, {s : RealPhase ι | MvPolynomial.aeval (fun i => (s i : ℂ)) p.val = 0}) ∩
      ⋂ i, ⋂ j, {s : RealPhase ι | 0 ≤ s (.inr (i, j))} := by
    ext s
    simp only [realPhaseSet, mem_setOf_eq, mem_inter_iff, mem_iInter, Subtype.forall, J]
  have hJ (p : J) : IsClosed {s : RealPhase ι | MvPolynomial.aeval (fun i => (s i : ℂ)) p.val = 0} :=
    isClosed_eq (contDiff_aeval_ofReal p.val).continuous continuous_const
  have hsign (i j : ι) : IsClosed {s : RealPhase ι | 0 ≤ s (.inr (i, j))} :=
    isClosed_le continuous_const (continuous_apply (Sum.inr (i, j) : PhaseIndex ι))
  rw [he]
  exact (isClosed_iInter hJ).inter (isClosed_iInter (fun i => isClosed_iInter (hsign i)))

private def coordinateNormPoly (a b : Fin 4) : PhasePolynomial (PhaseIndex ι) :=
  ∑ i, (MvPolynomial.X (.inl (a, i)) ^ 2 + MvPolynomial.X (.inl (b, i)) ^ 2)

private def reciprocalSumPoly : PhasePolynomial (PhaseIndex ι) :=
  ∑ i, ∑ j, MvPolynomial.X (.inr (i, j))

private theorem aeval_coordinateNormPoly (s : RealPhase ι) (a b : Fin 4) :
    MvPolynomial.aeval (fun i => (s i : ℂ)) (coordinateNormPoly a b) =
      (∑ i, ((s (.inl (a, i))) ^ 2 + (s (.inl (b, i))) ^ 2) : ℝ) := by
  simp [coordinateNormPoly]

private theorem aeval_reciprocalSumPoly (s : RealPhase ι) :
    MvPolynomial.aeval (fun i => (s i : ℂ)) reciprocalSumPoly =
      (∑ i, ∑ j, s (.inr (i, j)) : ℝ) := by
  simp [reciprocalSumPoly]

private theorem phaseNorm_constraints {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hT : ∀ t ∈ times, q.twiceKinetic t = q.twiceKinetic t₀)
    (hU : ∀ t ∈ times, q.potential t = q.potential t₀)
    {s : RealPhase ι} (hs : s ∈ q.realPhaseSet) :
    (∑ i, ((s (.inl (0, i))) ^ 2 + (s (.inl (1, i))) ^ 2)) = q.moment t₀ ∧
    (∑ i, ((s (.inl (2, i))) ^ 2 + (s (.inl (3, i))) ^ 2)) = q.twiceKinetic t₀ ∧
    (∑ i, ∑ j, s (.inr (i, j))) = 2 * q.potential t₀ := by
  have hpI : coordinateNormPoly (ι := ι) 0 1 - MvPolynomial.C (q.moment t₀ : ℂ) ∈
      polynomialFlowIdeal q.phaseValue times := by
    apply mem_polynomialFlowIdeal.mpr
    intro t ht
    rw [← q.cast_realPhaseAt t]
    simp only [map_sub, MvPolynomial.aeval_C, aeval_coordinateNormPoly, realPhaseAt,
      phaseValue, Complex.ofReal_re, sub_eq_zero]
    exact congrArg (fun r : ℝ => (r : ℂ)) (hI t ht)
  have hpT : coordinateNormPoly (ι := ι) 2 3 - MvPolynomial.C (q.twiceKinetic t₀ : ℂ) ∈
      polynomialFlowIdeal q.phaseValue times := by
    apply mem_polynomialFlowIdeal.mpr
    intro t ht
    rw [← q.cast_realPhaseAt t]
    simp only [map_sub, MvPolynomial.aeval_C, aeval_coordinateNormPoly, realPhaseAt,
      phaseValue, Complex.ofReal_re, sub_eq_zero]
    exact congrArg (fun r : ℝ => (r : ℂ)) (hT t ht)
  have hpU : reciprocalSumPoly (ι := ι) - MvPolynomial.C ((2 * q.potential t₀ : ℝ) : ℂ) ∈
      polynomialFlowIdeal q.phaseValue times := by
    apply mem_polynomialFlowIdeal.mpr
    intro t ht
    rw [← q.cast_realPhaseAt t]
    simp only [map_sub, MvPolynomial.aeval_C, aeval_reciprocalSumPoly,
      realPhaseAt, phaseValue, Complex.ofReal_re, sub_eq_zero]
    have h : (∑ i, ∑ j, (newtonDistance (q.x t) (q.y t) i j)⁻¹) = 2 * q.potential t := by
      unfold potential newtonPotential
      ring
    exact congrArg (fun r : ℝ => (r : ℂ)) (h.trans (congrArg (2 * ·) (hU t ht)))
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    simpa only [map_sub, aeval_coordinateNormPoly, MvPolynomial.aeval_C, sub_eq_zero] using hs.1 _ hpI
  · apply Complex.ofReal_injective
    simpa only [map_sub, aeval_coordinateNormPoly, MvPolynomial.aeval_C, sub_eq_zero] using hs.1 _ hpT
  · apply Complex.ofReal_injective
    simpa only [map_sub, aeval_reciprocalSumPoly, MvPolynomial.aeval_C, sub_eq_zero] using hs.1 _ hpU

private theorem isCompact_realPhaseSet (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    IsCompact q.realPhaseSet := by
  let I := q.moment t₀
  let T := q.twiceKinetic t₀
  let W := 2 * q.potential t₀
  have hU (t : ℝ) (ht : t ∈ times) := (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hT (t : ℝ) (ht : t ∈ times) := (q.potential_of_constant_inertia ho hc ht₀ ht hI).2
  have hnorm := q.phaseNorm_constraints hI hT hU (q.realPhaseAt_mem ht₀)
  have hW₀ : 0 ≤ W := by
    change 0 ≤ 2 * q.potential t₀
    rw [← hnorm.2.2]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => (q.realPhaseAt_mem ht₀).2 i j))
  let B := Real.sqrt I + Real.sqrt T + W
  have hB₀ : 0 ≤ B := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hW₀
  refine (isCompact_closedBall (0 : RealPhase ι) B).of_isClosed_subset
    q.isClosed_realPhaseSet (fun s hs => ?_)
  have h := q.phaseNorm_constraints hI hT hU hs
  have hbound (a b : Fin 4) (N : ℝ)
      (hN : (∑ i, ((s (.inl (a, i))) ^ 2 + (s (.inl (b, i))) ^ 2)) = N) (i : ι) :
      |s (.inl (a, i))| ≤ Real.sqrt N ∧ |s (.inl (b, i))| ≤ Real.sqrt N := by
    have he : (s (.inl (a, i))) ^ 2 + (s (.inl (b, i))) ^ 2 ≤ N := by
      rw [← hN]
      exact Finset.single_le_sum (fun k _ =>
        add_nonneg (sq_nonneg (s (.inl (a, k)))) (sq_nonneg (s (.inl (b, k)))))
          (Finset.mem_univ i)
    have hN₀ : 0 ≤ N := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans he
    constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp <;>
      rw [sq_abs, Real.sq_sqrt hN₀]
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans he
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB₀]
  rintro (⟨k, i⟩ | ⟨i, j⟩)
  · have hIB : Real.sqrt I ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg T]
    have hTB : Real.sqrt T ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg I]
    fin_cases k
    · exact ((hbound 0 1 I h.1 i).1).trans hIB
    · exact ((hbound 0 1 I h.1 i).2).trans hIB
    · exact ((hbound 2 3 T h.2.1 i).1).trans hTB
    · exact ((hbound 2 3 T h.2.1 i).2).trans hTB
  · rw [Real.norm_eq_abs, abs_of_nonneg (hs.2 i j)]
    have hW : s (.inr (i, j)) ≤ W := by
      change s (.inr (i, j)) ≤ 2 * q.potential t₀
      rw [← h.2.2]
      exact (Finset.single_le_sum (fun k _ => hs.2 i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hs.2 k l))
          (Finset.mem_univ i))
    exact hW.trans (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private def phaseSquaredDistance (s : RealPhase ι) (i j : ι) : ℝ :=
  (s (.inl (0, i)) - s (.inl (0, j))) ^ 2 + (s (.inl (1, i)) - s (.inl (1, j))) ^ 2

private theorem phaseReciprocal_constraint {s : RealPhase ι}
    (hs : ∀ p ∈ polynomialFlowIdeal q.phaseValue times,
      MvPolynomial.aeval (fun e => (s e : ℂ)) p = 0)
    (i j : ι) (hij : i ≠ j) :
    phaseSquaredDistance s i j * (s (.inr (i, j))) ^ 2 = 1 := by
  let X (k : Fin 4) (l : ι) : PhasePolynomial (PhaseIndex ι) := MvPolynomial.X (.inl (k, l))
  let p := ((X 0 i - X 0 j) ^ 2 + (X 1 i - X 1 j) ^ 2) *
    (MvPolynomial.X (.inr (i, j))) ^ 2 - 1
  have hp : p ∈ polynomialFlowIdeal q.phaseValue times := by
    apply mem_polynomialFlowIdeal.mpr
    intro t ht
    rw [← q.cast_realPhaseAt t]
    simp only [p, X, map_sub, map_mul, map_add, map_pow, map_one, MvPolynomial.aeval_X, sub_eq_zero]
    let d := newtonDistance (q.x t) (q.y t) i j
    have hd : squaredDistance (q.x t i, q.y t i) (q.x t j, q.y t j) * (d⁻¹) ^ 2 = 1 := by
      rw [← newtonDistance_sq]
      dsimp only [d]
      field_simp [(newtonDistance_pos (q.x t) (q.y t) i j (q.distinct t ht i j hij)).ne']
    simp only [realPhaseAt, phaseValue, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
    exact_mod_cast hd
  apply Complex.ofReal_injective
  simpa only [p, X, map_sub, map_mul, map_add, map_pow, map_one, MvPolynomial.aeval_X,
    sub_eq_zero, phaseSquaredDistance, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_one] using hs p hp

private theorem phaseReciprocal_diagonal {s : RealPhase ι}
    (hs : ∀ p ∈ polynomialFlowIdeal q.phaseValue times,
      MvPolynomial.aeval (fun e => (s e : ℂ)) p = 0)
    (i : ι) : s (.inr (i, i)) = 0 := by
  have hp : (MvPolynomial.X (.inr (i, i))) ∈ polynomialFlowIdeal q.phaseValue times := by
    apply mem_polynomialFlowIdeal.mpr
    intro t _
    simp [phaseValue]
  exact Complex.ofReal_eq_zero.mp (by simpa only [MvPolynomial.aeval_X] using hs _ hp)

private theorem locally_preserves_realPhaseSet (ho : IsOpen times)
    (s : RealPhase ι) (hs : s ∈ q.realPhaseSet) (t : ℝ) :
    ∃ f : ℝ → RealPhase ι, f t = s ∧ ∀ᶠ τ in 𝓝 t,
      HasDerivAt f (phaseRealVectorField (f τ)) τ ∧ f τ ∈ q.realPhaseSet := by
  obtain ⟨f, hf₀, ε, hε, hf⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiff t
    (x₀ := s) contDiff_phaseRealVectorField
  let A := Ioo (t - ε) (t + ε)
  have ht : t ∈ A := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  let x (τ : ℝ) (e : PhaseIndex ι) := (f τ e : ℂ)
  have hx (τ : ℝ) (hτ : τ ∈ A) (e : PhaseIndex ι) :
      HasDerivAt (fun u => x u e) (MvPolynomial.aeval (x τ) (phaseVectorField e)) τ := by
    rw [show MvPolynomial.aeval (x τ) (phaseVectorField e) = (phaseRealVectorField (f τ) e : ℂ)
      from eval_phaseVectorField_ofReal (f τ) e]
    exact ofReal_hasDerivAt (hasDerivAt_pi.mp (hf τ hτ) e)
  have hz (τ : ℝ) (hτ : τ ∈ A) (p : PhasePolynomial (PhaseIndex ι))
      (hp : p ∈ polynomialFlowIdeal q.phaseValue times) :
      MvPolynomial.aeval (x τ) p = 0 := by
    apply polynomial_zero_of_zero_lieJets phaseVectorField x
      (convex_Ioo _ _).isPreconnected hx p ht hτ
    intro n
    change MvPolynomial.aeval (fun e => (f t e : ℂ)) (lieJet phaseVectorField p n) = 0
    rw [hf₀]
    apply hs.1
    exact mem_polynomialFlowIdeal.mpr (lieJets_zero_of_zero_on_open phaseVectorField
      q.phaseValue ho (fun _ h e => q.hasDerivAt_phaseValue h e) p (mem_polynomialFlowIdeal.mp hp) n)
  have hsign (i j : ι) : ∀ᶠ τ in 𝓝 t, 0 ≤ f τ (.inr (i, j)) := by
    by_cases hij : i = j
    · subst j
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      rw [q.phaseReciprocal_diagonal (hz τ hτ) i]
    · have hn : s (.inr (i, j)) ≠ 0 := by
        intro h
        have he := q.phaseReciprocal_constraint hs.1 i j hij
        simp [h] at he
      have hp : 0 < f t (.inr (i, j)) := hf₀ ▸ lt_of_le_of_ne (hs.2 i j) hn.symm
      exact (((continuous_apply (.inr (i, j))).continuousAt.comp (hf t ht).continuousAt).eventually
        (lt_mem_nhds hp)).mono (fun _ h => h.le)
  refine ⟨f, hf₀, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    eventually_all.mpr (fun i => eventually_all.mpr (hsign i))] with τ hτ hsgn
  exact ⟨hf τ hτ, hz τ hτ, hsgn⟩

private theorem phaseDistance_noncollision {s : RealPhase ι} (hs : s ∈ q.realPhaseSet)
    (i j : ι) (hij : i ≠ j) :
    (s (.inl (0, i)), s (.inl (1, i))) ≠ (s (.inl (0, j)), s (.inl (1, j))) := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only at hx hy
  have hc := q.phaseReciprocal_constraint hs.1 i j hij
  simp [phaseSquaredDistance, hx, hy] at hc

private theorem phaseReciprocal_eq {s : RealPhase ι} (hs : s ∈ q.realPhaseSet) (i j : ι) :
    s (.inr (i, j)) =
      (newtonDistance (fun k => s (.inl (0, k))) (fun k => s (.inl (1, k))) i j)⁻¹ := by
  by_cases hij : i = j
  · subst j
    simp [q.phaseReciprocal_diagonal hs.1 i]
  · let d := newtonDistance (fun k => s (.inl (0, k))) (fun k => s (.inl (1, k))) i j
    have hd : 0 < d := newtonDistance_pos _ _ _ _ (q.phaseDistance_noncollision hs i j hij)
    have he : (d * s (.inr (i, j))) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, newtonDistance_sq, one_pow]
      exact q.phaseReciprocal_constraint hs.1 i j hij
    have hp : d * s (.inr (i, j)) = 1 := by
      have hn : 0 ≤ d * s (.inr (i, j)) := mul_nonneg hd.le (hs.2 i j)
      exact le_antisymm ((sq_le_sq₀ hn zero_le_one).mp he.le)
        ((sq_le_sq₀ zero_le_one hn).mp he.ge)
    exact eq_inv_of_mul_eq_one_right hp

/-- A collision-free constant-inertia trajectory on a connected open time
    interval admits a complete Newtonian trajectory through any of its
    phase states. Every polynomial phase relation on the original interval
    holds on the complete trajectory. -/
theorem exists_complete_of_constant_inertia (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    ∃ r : NewtonianTrajectory ι univ, r.phaseValue t₀ = q.phaseValue t₀ ∧
      (∀ t, r.moment t = q.moment t₀) ∧
      ∀ p ∈ polynomialFlowIdeal q.phaseValue times, ∀ t, MvPolynomial.aeval (r.phaseValue t) p = 0 := by
  obtain ⟨f, hf₀, hf⟩ := exists_complete_flow_in_compact contDiff_phaseRealVectorField
    (q.isCompact_realPhaseSet ho hc ht₀ hI) (q.locally_preserves_realPhaseSet ho)
    t₀ (q.realPhaseAt_mem ht₀)
  let r : NewtonianTrajectory ι univ :=
    { x := fun t i => f t (.inl (0, i))
      y := fun t i => f t (.inl (1, i))
      vx := fun t i => f t (.inl (2, i))
      vy := fun t i => f t (.inl (3, i))
      distinct := fun t _ i j h => q.phaseDistance_noncollision (hf t).2 i j h
      dx := fun t _ i => ((hasDerivAt_pi.mp (hf t).1) (.inl (0, i))).congr_deriv
        (phaseRealVectorField_position (f t) i).1
      dy := fun t _ i => ((hasDerivAt_pi.mp (hf t).1) (.inl (1, i))).congr_deriv
        (phaseRealVectorField_position (f t) i).2
      dvx := fun t _ i => ((hasDerivAt_pi.mp (hf t).1) (.inl (2, i))).congr_deriv (by
        rw [(phaseRealVectorField_velocity (f t) i).1]
        unfold newtonAcceleration
        apply Finset.sum_congr rfl
        intro j _
        rw [q.phaseReciprocal_eq (hf t).2 i j, inv_pow, div_eq_mul_inv])
      dvy := fun t _ i => ((hasDerivAt_pi.mp (hf t).1) (.inl (3, i))).congr_deriv (by
        rw [(phaseRealVectorField_velocity (f t) i).2]
        unfold newtonAcceleration
        apply Finset.sum_congr rfl
        intro j _
        rw [q.phaseReciprocal_eq (hf t).2 i j, inv_pow, div_eq_mul_inv]) }
  have hphase (t : ℝ) : r.phaseValue t = fun i => (f t i : ℂ) := by
    funext e
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k <;> rfl
    · exact congrArg (fun a : ℝ => (a : ℂ)) (q.phaseReciprocal_eq (hf t).2 i j).symm
  refine ⟨r, by rw [hphase, hf₀, q.cast_realPhaseAt], ?_, fun p hp t => ?_⟩
  · intro t
    have hU (τ : ℝ) (hτ : τ ∈ times) := (q.potential_of_constant_inertia ho hc ht₀ hτ hI).1
    have hT (τ : ℝ) (hτ : τ ∈ times) := (q.potential_of_constant_inertia ho hc ht₀ hτ hI).2
    exact (q.phaseNorm_constraints hI hT hU (hf t).2).1
  · rw [hphase]
    exact (hf t).2.1 p hp

end
end SaariVerification.NewtonianTrajectory
