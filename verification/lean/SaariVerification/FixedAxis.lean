import SaariVerification.NewtonianContinuation

/-!
In a collision-free horizontal trajectory the rightmost body stays
rightmost. With bounded inertia its leftward acceleration has a uniform
positive magnitude. A constant-inertia solution cannot stay in this
configuration for all time.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- A complete collision-free Newtonian trajectory on a fixed horizontal
    line cannot have constant inertia. -/
theorem false_of_complete_horizontal_constant_inertia
    (q : NewtonianTrajectory ι Set.univ) (hy : ∀ t i, q.y t i = 0)
    (hI : ∀ t, q.moment t = q.moment 0) : False := by
  let I := q.moment 0
  have hIpos : 0 < I := q.moment_positive (Set.mem_univ 0)
  let R := 2 * Real.sqrt I
  have hRpos : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr hIpos)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (q.x 0)
    ⟨Classical.choice (inferInstance : Nonempty ι), Finset.mem_univ _⟩
  have hne (t : ℝ) (j : ι) (hj : j ≠ i) : q.x t j ≠ q.x t i := by
    intro h
    exact q.distinct t (Set.mem_univ t) j i hj (Prod.ext h (by rw [hy t j, hy t i]))
  have hRight (t : ℝ) (j : ι) (hj : j ≠ i) : q.x t j < q.x t i := by
    let g (τ : ℝ) := q.x τ i - q.x τ j
    have hg : Continuous g := continuous_iff_continuousAt.mpr (fun τ =>
      ((q.dx τ (Set.mem_univ τ) i).sub (q.dx τ (Set.mem_univ τ) j)).continuousAt)
    have hp : 0 < g 0 := sub_pos.mpr (lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hne 0 j hj))
    have hzero : ∀ τ, g τ ≠ 0 := fun τ h => hne τ j hj (sub_eq_zero.mp h).symm
    have hpos : 0 < g t := by
      by_contra! hneg
      have hlt : g t < 0 := lt_of_le_of_ne hneg (hzero t)
      have hconn := isPreconnected_univ.image g hg.continuousOn
      have hmem : (0 : ℝ) ∈ g '' Set.univ :=
        hconn.ordConnected.out ⟨t, Set.mem_univ t, rfl⟩ ⟨0, Set.mem_univ 0, rfl⟩ ⟨hlt.le, hp.le⟩
      obtain ⟨τ, _, hτ⟩ := hmem
      exact hzero τ hτ
    exact sub_pos.mp hpos
  have hx (t : ℝ) (j : ι) : |q.x t j| ≤ Real.sqrt I := by
    have hs : (q.x t j) ^ 2 ≤ q.moment t := by
      unfold moment inertia
      refine (le_add_of_nonneg_right (sq_nonneg (q.y t j))).trans ?_
      apply Finset.single_le_sum (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact Finset.mem_univ j
    rw [hI t] at hs
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg I)).mp
    rwa [sq_abs, Real.sq_sqrt hIpos.le]
  have hd (t : ℝ) (j : ι) (hj : j ≠ i) :
      newtonDistance (q.x t) (q.y t) i j = q.x t i - q.x t j := by
    unfold newtonDistance squaredDistance
    rw [hy t i, hy t j]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr (hRight t j hj))]
  let κ := R⁻¹ ^ 2
  have hκpos : 0 < κ := sq_pos_of_pos (inv_pos.mpr hRpos)
  have hforce (t : ℝ) (j : ι) (hj : j ≠ i) :
      (q.x t j - q.x t i) / newtonDistance (q.x t) (q.y t) i j ^ 3 ≤ -κ := by
    let d := q.x t i - q.x t j
    have hdp : 0 < d := sub_pos.mpr (hRight t j hj)
    have hle : d ≤ R := by
      dsimp only [d, R]
      have h₁ := (abs_le.mp (hx t i)).2
      have h₂ := (abs_le.mp (hx t j)).1
      linarith
    have he : (q.x t j - q.x t i) / newtonDistance (q.x t) (q.y t) i j ^ 3 = -(d⁻¹ ^ 2) := by
      rw [hd t j hj]
      change (q.x t j - q.x t i) / d ^ 3 = -(d⁻¹ ^ 2)
      rw [show q.x t j - q.x t i = -d by dsimp only [d]; ring]
      field_simp [hdp.ne']
      ring
    rw [he, neg_le_neg_iff]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hRpos.le) (inv_anti₀ hdp hle) 2
  have hacc (t : ℝ) : newtonAcceleration (q.x t) (q.y t) (q.x t) i ≤ -κ := by
    obtain ⟨j, hj⟩ := exists_ne i
    unfold newtonAcceleration
    let f (k : ι) := (q.x t k - q.x t i) / newtonDistance (q.x t) (q.y t) i k ^ 3
    change (∑ k, f k) ≤ -κ
    have hnonneg (k : ι) (_ : k ∈ Finset.univ) : 0 ≤ -f k := by
      apply neg_nonneg.mpr
      by_cases hki : k = i
      · simp [f, hki]
      · exact (hforce t k hki).trans (neg_nonpos.mpr hκpos.le)
    have hs := Finset.single_le_sum hnonneg (Finset.mem_univ j)
    rw [Finset.sum_neg_distrib, neg_le_neg_iff] at hs
    exact hs.trans (hforce t j hj)
  let K := q.twiceKinetic 0
  have hK (t : ℝ) : q.twiceKinetic t = K :=
    (q.potential_of_constant_inertia isOpen_univ isPreconnected_univ
      (Set.mem_univ 0) (Set.mem_univ t) (fun τ _ => hI τ)).2
  have hv (t : ℝ) : -Real.sqrt K ≤ q.vx t i := by
    have hs : (q.vx t i) ^ 2 ≤ q.twiceKinetic t := by
      unfold twiceKinetic speedSquared
      refine (le_add_of_nonneg_right (sq_nonneg (q.vy t i))).trans ?_
      apply Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact Finset.mem_univ i
    rw [hK t] at hs
    have hKn : 0 ≤ K := (sq_nonneg _).trans hs
    have ha : |q.vx t i| ≤ Real.sqrt K := by
      apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg K)).mp
      rwa [sq_abs, Real.sq_sqrt hKn]
    exact (abs_le.mp ha).1
  have hg (t : ℝ) : HasDerivAt (fun τ => q.vx τ i + κ * τ)
      (newtonAcceleration (q.x t) (q.y t) (q.x t) i + κ) t := by
    simpa using (q.dvx t (Set.mem_univ t) i).add ((hasDerivAt_id t).const_mul κ)
  have hanti : Antitone (fun t => q.vx t i + κ * t) :=
    antitone_of_deriv_nonpos (fun t => (hg t).differentiableAt)
      (fun t => by rw [(hg t).deriv]; linarith only [hacc t])
  let T := (q.vx 0 i + Real.sqrt K + 1) / κ
  have hT : 0 ≤ T := div_nonneg (by linarith only [hv 0]) hκpos.le
  have hcontra := hanti hT
  change q.vx T i + κ * T ≤ q.vx 0 i + κ * 0 at hcontra
  have hprod : κ * T = q.vx 0 i + Real.sqrt K + 1 := by dsimp only [T]; field_simp [hκpos.ne']
  rw [hprod, mul_zero, add_zero] at hcontra
  linarith only [hcontra, hv T]

/-- A collision-free Newtonian trajectory with all positions on a fixed
    horizontal line cannot have constant inertia on an open interval. -/
theorem false_of_horizontal_constant_inertia {times : Set ℝ}
    (q : NewtonianTrajectory ι times) (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hy : ∀ t ∈ times, ∀ i, q.y t i = 0)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) : False := by
  obtain ⟨r, _, hrI, hr⟩ := q.exists_complete_of_constant_inertia ho hc ht₀ hI
  refine false_of_complete_horizontal_constant_inertia r ?_
    (fun t => (hrI t).trans (hrI 0).symm)
  intro t i
  let p : PhasePolynomial (PhaseIndex ι) := MvPolynomial.X (.inl (1, i))
  have hp : p ∈ polynomialFlowIdeal q.phaseValue times := mem_polynomialFlowIdeal.mpr
    (fun τ hτ => by simp [p, phaseValue, hy τ hτ i])
  exact Complex.ofReal_eq_zero.mp (by simpa [p, phaseValue] using hr p hp t)

end
end SaariVerification.NewtonianTrajectory
