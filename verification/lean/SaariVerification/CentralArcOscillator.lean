import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SaariVerification.OrbitDimension

namespace SaariVerification

private theorem oscillator_solution {times : Set ℝ} (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (ω : ℝ) (hω : 0 < ω) (x v : ℝ → ℝ)
    (hx : ∀ t ∈ times, HasDerivAt x (v t) t) (hv : ∀ t ∈ times, HasDerivAt v (-(ω ^ 2) * x t) t)
    (t : ℝ) (ht : t ∈ times) :
    x t = x t₀ * Real.cos (ω * (t - t₀)) + (v t₀ / ω) * Real.sin (ω * (t - t₀)) := by
  classical
  let s (t : ℝ) := ω * (t - t₀)
  let a := x t₀
  let b := v t₀ / ω
  let X (t : ℝ) := a * Real.cos (s t) + b * Real.sin (s t)
  let V (t : ℝ) := a * (-Real.sin (s t) * ω) + b * (Real.cos (s t) * ω)
  have hs (t : ℝ) : HasDerivAt s ω t := by
    simpa only [s, mul_one] using ((hasDerivAt_id t).sub_const t₀).const_mul ω
  have hX (t : ℝ) : HasDerivAt X (V t) t :=
    (((hs t).cos).const_mul a).add (((hs t).sin).const_mul b)
  have hV (t : ℝ) : HasDerivAt V (-(ω ^ 2) * X t) t := by
    convert ((((hs t).sin.neg).mul_const ω).const_mul a).add
      ((((hs t).cos).mul_const ω).const_mul b) using 1
    dsimp only [X]
    ring
  let E (t : ℝ) := (v t - V t) ^ 2 + ω ^ 2 * (x t - X t) ^ 2
  have hE (u : ℝ) (hu : u ∈ times) : HasDerivAt E 0 u := by
    convert (((hv u hu).sub (hV u)).pow 2).add
      ((((hx u hu).sub (hX u)).pow 2).const_mul (ω ^ 2)) using 1
    ring
  have hE₀ : E t₀ = 0 := by
    have hb : b * ω = v t₀ := div_mul_cancel₀ _ hω.ne'
    simp only [E, V, X, s, a, sub_self, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero,
      zero_add, one_mul, zero_mul, hb, zero_pow (by decide : 2 ≠ 0), mul_one, add_zero]
  have hEt : E t = 0 := (ho.is_const_of_deriv_eq_zero hc
    (fun u hu => (hE u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hE u hu).deriv)
    ht ht₀).trans hE₀
  change x t = X t
  by_contra h
  have hPos : 0 < E t := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (sq_pos_of_pos hω) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  exact hPos.ne' hEt

namespace NewtonianTrajectory

open scoped BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

/-- On an arc with constant positive central multiplier, all squared
distances are affine in the same two functions of time. -/
theorem squaredDistanceProfile_affine_of_central_arc (ho : IsOpen times) (hc : IsPreconnected times)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (m : ℝ) (hm : 0 < m)
    (hX : ∀ t ∈ times, ∀ i, newtonAcceleration (q.x t) (q.y t) (q.x t) i = -m * q.x t i)
    (hY : ∀ t ∈ times, ∀ i, newtonAcceleration (q.x t) (q.y t) (q.y t) i = -m * q.y t i) :
    ∃ a b c : (Fin 4 × Fin 4) → ℝ, ∃ u v : ℝ → ℝ,
      ∀ t ∈ times, ∀ e, q.squaredDistanceProfile t e = a e + b e * u t + c e * v t := by
  let ω := Real.sqrt m
  have hω : 0 < ω := Real.sqrt_pos.mpr hm
  have hωSq : ω ^ 2 = m := Real.sq_sqrt hm.le
  let C (t : ℝ) := Real.cos (ω * (t - t₀))
  let S (t : ℝ) := Real.sin (ω * (t - t₀))
  let ax (e : Fin 4 × Fin 4) := q.x t₀ e.1 - q.x t₀ e.2
  let ay (e : Fin 4 × Fin 4) := q.y t₀ e.1 - q.y t₀ e.2
  let bx (e : Fin 4 × Fin 4) := q.vx t₀ e.1 / ω - q.vx t₀ e.2 / ω
  let by' (e : Fin 4 × Fin 4) := q.vy t₀ e.1 / ω - q.vy t₀ e.2 / ω
  refine ⟨fun e => ax e ^ 2 + ay e ^ 2,
    fun e => bx e ^ 2 + by' e ^ 2 - (ax e ^ 2 + ay e ^ 2),
    fun e => 2 * (ax e * bx e + ay e * by' e), fun t => S t ^ 2, fun t => C t * S t, ?_⟩
  intro t ht e
  have hx (i : Fin 4) : q.x t i = q.x t₀ i * C t + q.vx t₀ i / ω * S t :=
    oscillator_solution ho hc ht₀ ω hω (fun u => q.x u i) (fun u => q.vx u i)
      (fun u hu => q.dx u hu i) (fun u hu => by rw [hωSq, ← hX u hu i]; exact q.dvx u hu i) t ht
  have hy (i : Fin 4) : q.y t i = q.y t₀ i * C t + q.vy t₀ i / ω * S t :=
    oscillator_solution ho hc ht₀ ω hω (fun u => q.y u i) (fun u => q.vy u i)
      (fun u hu => q.dy u hu i) (fun u hu => by rw [hωSq, ← hY u hu i]; exact q.dvy u hu i) t ht
  have hu : C t ^ 2 + S t ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hx' : q.x t e.1 - q.x t e.2 = ax e * C t + bx e * S t := by
    rw [hx e.1, hx e.2]
    dsimp only [ax, bx]
    ring
  have hy' : q.y t e.1 - q.y t e.2 = ay e * C t + by' e * S t := by
    rw [hy e.1, hy e.2]
    dsimp only [ay, by']
    ring
  change (q.x t e.1 - q.x t e.2) ^ 2 + (q.y t e.1 - q.y t e.2) ^ 2 = _
  rw [hx', hy']
  linear_combination (ax e ^ 2 + ay e ^ 2) * hu

/-- Two common scalar functions suffice to bound the dimension of the
ordered squared-distance closure of an affine profile. -/
theorem distance_dimension_le_two_of_affine_profile (a b c : (Fin 4 × Fin 4) → ℝ) (u v : ℝ → ℝ)
    (h : ∀ t ∈ times, ∀ e, q.squaredDistanceProfile t e = a e + b e * u t + c e * v t) :
    ringKrullDim q.DistanceCoordinateRing ≤ 2 := by
  let A := MvPolynomial (Fin 2) ℂ
  let f : DistancePolynomial (Fin 4) →ₐ[ℂ] A := MvPolynomial.aeval (fun e =>
    MvPolynomial.C (a e : ℂ) + MvPolynomial.C (b e : ℂ) * MvPolynomial.X 0 +
      MvPolynomial.C (c e : ℂ) * MvPolynomial.X 1)
  have hker : RingHom.ker f ≤ q.distanceIdeal := by
    intro p hp
    apply Ideal.mem_iInf.mpr
    intro t
    let g : A →ₐ[ℂ] ℂ := MvPolynomial.aeval (![u t, v t] : Fin 2 → ℂ)
    have hg : g.comp f = q.distanceEvaluation t := by
      apply MvPolynomial.algHom_ext
      intro e
      have hC (z : ℂ) : g (MvPolynomial.C z) = z := MvPolynomial.aeval_C _ z
      have h₀ : g (MvPolynomial.X 0) = (u t : ℂ) := MvPolynomial.aeval_X _ 0
      have h₁ : g (MvPolynomial.X 1) = (v t : ℂ) := MvPolynomial.aeval_X _ 1
      have hF : f (MvPolynomial.X e) = MvPolynomial.C (a e : ℂ) + MvPolynomial.C (b e : ℂ) *
          MvPolynomial.X 0 + MvPolynomial.C (c e : ℂ) * MvPolynomial.X 1 := MvPolynomial.aeval_X _ e
      rw [AlgHom.comp_apply, hF, distanceEvaluation, MvPolynomial.aeval_X]
      simp only [map_add, map_mul, hC, h₀, h₁]
      exact_mod_cast (h t t.property e).symm
    change q.distanceEvaluation t p = 0
    rw [← hg, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  have hφ := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hker) (Ideal.Quotient.factor_surjective hker)
  refine hφ.trans ?_
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange f).toRingEquiv]
  letI : Algebra.FiniteType ℂ f.range :=
    Algebra.FiniteType.of_surjective inferInstance f.rangeRestrict f.rangeRestrict_surjective
  have hTr := trdeg_le_of_injective f.range.val Subtype.val_injective
  have hA : Algebra.trdeg ℂ A = 2 := by simp [A, MvPolynomial.trdeg_of_isDomain]
  have hNat : (Algebra.trdeg ℂ f.range).toNat ≤ 2 := by
    rw [hA] at hTr
    have hh := Cardinal.toNat_le_toNat hTr (Cardinal.nat_lt_aleph0 2)
    change _ ≤ Cardinal.toNat ((2 : ℕ) : Cardinal) at hh
    rwa [Cardinal.toNat_natCast] at hh
  exact (ringKrullDim_le_trdeg ℂ f.range).trans (by exact_mod_cast hNat)

private theorem central_acceleration_of_open_arc (hc : IsPreconnected times) (m : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hSub : s ⊆ times) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h : ∀ t ∈ s,
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.x t) i = -m * q.x t i) ∧
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.y t) i = -m * q.y t i)) :
    ∀ t ∈ times,
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.x t) i = -m * q.x t i) ∧
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.y t) i = -m * q.y t i) := by
  let p (a b : Fin 4) (i : Fin 4) : PhasePolynomial (PhaseIndex (Fin 4)) :=
    phaseVectorField (.inl (b, i)) + MvPolynomial.C (m : ℂ) * MvPolynomial.X (.inl (a, i))
  have hX (t : ℝ) (ht : t ∈ times) (i : Fin 4) : MvPolynomial.aeval (q.phaseValue t) (p 0 2 i) =
      ((newtonAcceleration (q.x t) (q.y t) (q.x t) i + m * q.x t i : ℝ) : ℂ) := by
    have he := (q.hasDerivAt_phaseValue ht (.inl (2, i))).unique (ofReal_hasDerivAt (q.dvx t ht i))
    simp [p, he, phaseValue]
  have hY (t : ℝ) (ht : t ∈ times) (i : Fin 4) : MvPolynomial.aeval (q.phaseValue t) (p 1 3 i) =
      ((newtonAcceleration (q.x t) (q.y t) (q.y t) i + m * q.y t i : ℝ) : ℂ) := by
    have he := (q.hasDerivAt_phaseValue ht (.inl (3, i))).unique (ofReal_hasDerivAt (q.dvy t ht i))
    simp [p, he, phaseValue]
  have hAll (P : PhasePolynomial (PhaseIndex (Fin 4))) (hZero : ∀ t ∈ s, MvPolynomial.aeval (q.phaseValue t) P = 0) :=
    polynomial_zero_of_zero_on_open phaseVectorField q.phaseValue hc (fun _ ht i => q.hasDerivAt_phaseValue ht i)
      P hs hSub ht₀ hZero
  intro t ht
  constructor <;> intro i
  · have he := hAll (p 0 2 i) (fun u hu => by rw [hX u (hSub hu), (h u hu).1 i]; simp) t ht
    rw [hX t ht, Complex.ofReal_eq_zero] at he
    linarith only [he]
  · have he := hAll (p 1 3 i) (fun u hu => by rw [hY u (hSub hu), (h u hu).2 i]; simp) t ht
    rw [hY t ht, Complex.ofReal_eq_zero] at he
    linarith only [he]

/-- A nonrigid dimension-three constant-inertia orbit meets the regular
noncollinear part of its positive shape level. -/
theorem exists_noncentral_noncollinear_of_dimension_three (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬q.IsRigidRotation)
    (hDimension : 3 ≤ ringKrullDim q.DistanceCoordinateRing) :
    ∃ t ∈ times, (∃ i j k : Fin 4, (q.x t i - q.x t k) * (q.y t j - q.y t k) -
      (q.y t i - q.y t k) * (q.x t j - q.x t k) ≠ 0) ∧
      ¬((∀ i, newtonAcceleration (q.x t) (q.y t) (q.x t) i = -(q.potential t₀ / q.moment t₀) * q.x t i) ∧
        (∀ i, newtonAcceleration (q.x t) (q.y t) (q.y t) i = -(q.potential t₀ / q.moment t₀) * q.y t i)) := by
  classical
  have hn : ¬ q.IsCollinear := fun h => hNonrigid (q.rigid_of_collinear ho hc hcenter h ht₀ hI)
  rw [IsCollinear] at hn
  push_neg at hn
  obtain ⟨t₁, ht₁, i, j, k, hTriangle⟩ := hn
  let A (t : ℝ) := (q.x t i - q.x t k) * (q.y t j - q.y t k) - (q.y t i - q.y t k) * (q.x t j - q.x t k)
  let s := times ∩ A ⁻¹' ({0}ᶜ : Set ℝ)
  let m := q.potential t₀ / q.moment t₀
  have hDX (i : Fin 4) : ContinuousOn (fun t => q.x t i) times :=
    fun t ht => (q.dx t ht i).continuousAt.continuousWithinAt
  have hDY (i : Fin 4) : ContinuousOn (fun t => q.y t i) times :=
    fun t ht => (q.dy t ht i).continuousAt.continuousWithinAt
  have hA : ContinuousOn A times :=
    (((hDX i).sub (hDX k)).mul ((hDY j).sub (hDY k))).sub
      (((hDY i).sub (hDY k)).mul ((hDX j).sub (hDX k)))
  have hs : IsOpen s := hA.isOpen_inter_preimage ho isClosed_singleton.isOpen_compl
  have ht₁' : t₁ ∈ s := ⟨ht₁, hTriangle⟩
  by_contra h
  have he (t : ℝ) (ht : t ∈ s) :
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.x t) i = -m * q.x t i) ∧
      (∀ i, newtonAcceleration (q.x t) (q.y t) (q.y t) i = -m * q.y t i) := by
    by_contra hForce
    exact h ⟨t, ht.1, ⟨i, j, k, ht.2⟩, hForce⟩
  have hAll := q.central_acceleration_of_open_arc hc m hs Set.inter_subset_left ht₁' he
  obtain ⟨a, b, c, u, v, hProfile⟩ := q.squaredDistanceProfile_affine_of_central_arc ho hc ht₀ m
    (div_pos (q.potential_positive ht₀) (q.moment_positive ht₀))
    (fun t ht => (hAll t ht).1) (fun t ht => (hAll t ht).2)
  exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) (hDimension.trans (q.distance_dimension_le_two_of_affine_profile a b c u v hProfile))

end NewtonianTrajectory
end SaariVerification
