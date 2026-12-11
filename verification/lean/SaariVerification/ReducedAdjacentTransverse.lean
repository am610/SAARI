import SaariVerification.AdjacentTransversePositions
import SaariVerification.FiniteBoundaryBinaryEdge
import SaariVerification.ReducedAdjacentReciprocals
import SaariVerification.ReducedAdjacentTangential

/-!
Apply the transverse adjacent force comparison to the circular equations
of the reduced Newtonian trajectory in a regular local frame.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 8500000 in
/-- A finite transverse valuation of the reduced trajectory cannot have
    just the two adjacent zero signed distances `01` and `02`. -/
theorem reducedField_finite_transverse_adjacent_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z) (m : ℕ)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTransverse : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A))
    (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) : False := by
  let K := q.ReducedPhaseFunctionField i j
  let T := f.toRingHom.range
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let w (a b : Fin 4) := p (.inr (a, b))
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let D₀ := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let Z := f z
  let scale := Z ^ m
  let D : Derivation ℂ K K := scale • D₀
  let d : Derivation ℂ A A := regularDerivationRestrict f hf D hRegular
  have hD (a : A) : f (d a) = D (f a) := regularDerivationRestrict_apply f hf D hRegular a
  have hd : IsUnit (d z) := by
    obtain ⟨u, hu⟩ := hTransverse
    have he : d z = (u : A) := hf ((hD z).trans hu)
    exact he ▸ u.isUnit
  let ρ := IsLocalRing.residue A
  have hzM : z ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal z).mpr hz.not_isUnit
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hExterior := q.reduced_reciprocals_regular_except_adjacent hij f r hLength hUnits
  obtain ⟨n, u, v, hn, hR₀, hR₁, hOpp, _⟩ :=
    q.reducedField_exists_finite_adjacent_orders hij ho hc ht₀ hI f hf z hz r hLength hZero hExterior
  let η := algebraMap ℂ K Complex.I
  have hη : η ^ 2 = -1 := by
    simpa only [η, map_pow, map_neg, map_one] using congrArg (algebraMap ℂ K) Complex.I_sq
  obtain ⟨rot, err, _, hSpin₀, hSpinInv₀⟩ :=
    q.reducedField_exists_approximate_rotation hij ho hc ht₀ hI Complex.I f hf z hzM m 0
      hPositions hRegular hTransverse
  let t := f (rot : A)
  let Ω := q.reducedFieldAngularRate (i := i) (j := j)
  have hSpin : D t = (η * (scale * Ω) + f err) * t := by
    simpa only [pow_zero, one_mul] using hSpin₀
  have hSpinInv : D t⁻¹ = (algebraMap ℂ K (-Complex.I) * (scale * Ω) + f (-err)) * t⁻¹ := by
    rw [map_neg, map_neg, neg_mul]
    simpa only [sub_eq_add_neg, pow_zero, one_mul] using hSpinInv₀
  let X (a : Fin 4) := t * (p (.inl (0, a)) + η * p (.inl (1, a)))
  let Y (a : Fin 4) := t⁻¹ * (p (.inl (0, a)) - η * p (.inl (1, a)))
  let V (a : Fin 4) := t * (p (.inl (2, a)) + η * p (.inl (3, a)))
  let W (a : Fin 4) := t⁻¹ * (p (.inl (2, a)) - η * p (.inl (3, a)))
  have ht : t ∈ T := ⟨rot, rfl⟩
  have htNe : t ≠ 0 := (rot.isUnit.map f).ne_zero
  have htInv : t⁻¹ ∈ T := ⟨↑rot⁻¹, map_units_inv f rot⟩
  have hEta : η ∈ T := ⟨algebraMap ℂ A Complex.I, f.commutes _⟩
  have hXreg (a : Fin 4) : X a ∈ T :=
    T.mul_mem ht (T.add_mem (hPositions a).1 (T.mul_mem hEta (hPositions a).2))
  have hYreg (a : Fin 4) : Y a ∈ T :=
    T.mul_mem htInv (T.sub_mem (hPositions a).1 (T.mul_mem hEta (hPositions a).2))
  choose x hx using hXreg
  choose y hy using hYreg
  have hfx (a : Fin 4) : f (x a) = X a := hx a
  have hfy (a : Fin 4) : f (y a) = Y a := hy a
  let F (p : Fin 4 → A) (a : Fin 4) := ∑ b, (f (p b) - f (p a)) * w a b ^ 3
  have hLawX (a : Fin 4) :
      D (f (x a)) = scale * V a + f err * f (x a) ∧ D (V a) = scale * F x a + f err * V a := by
    simpa only [hfx, F, X, V] using
      q.reducedField_rotated_circular_dynamics hij ho hc ⟨t₀, ht₀⟩ Complex.I Complex.I_sq scale
        (f err) t hSpin a
  have hLawY (a : Fin 4) :
      D (f (y a)) = scale * W a + f (-err) * f (y a) ∧ D (W a) = scale * F y a + f (-err) * W a := by
    simpa only [hfy, F, Y, W, η, map_neg, neg_mul, ← sub_eq_add_neg] using
      q.reducedField_rotated_circular_dynamics hij ho hc ⟨t₀, ht₀⟩ (-Complex.I)
        (by simpa only [neg_sq] using Complex.I_sq) scale (f (-err)) t⁻¹ hSpinInv a
  have hRad (e : Fin 6) : (x (fourPairs e).1 - x (fourPairs e).2) *
      (y (fourPairs e).1 - y (fourPairs e).2) = r e ^ 2 := by
    apply hf
    rw [map_mul f, map_pow f, map_sub f, map_sub f, hfx, hfx, hfy, hfy, hLength]
    dsimp only [X, Y]
    rw [rotated_circular_difference_product _ _ _ _ _ _ hη htNe]
    exact q.reducedField_signedDistance_sq hij (fourPairs e).1 (fourPairs e).2
  have hRad₀ : (x 1 - x 0) * (y 1 - y 0) = r 0 ^ 2 := by
    calc
      _ = (x 0 - x 1) * (y 0 - y 1) := by ring
      _ = _ := hRad 0
  have hRad₁ : (x 2 - x 0) * (y 2 - y 0) = r 1 ^ 2 := by
    calc
      _ = (x 0 - x 2) * (y 0 - y 2) := by ring
      _ = _ := hRad 1
  have hZero₀ : ρ (x 1 - x 0) * ρ (y 1 - y 0) = 0 := by
    rw [← map_mul ρ, hRad₀, hR₀, map_pow, map_mul, map_pow, hzR, zero_pow hn, zero_mul]
    norm_num
  have hZero₁ : ρ (x 2 - x 0) * ρ (y 2 - y 0) = 0 := by
    rw [← map_mul ρ, hRad₁, hR₁, map_pow, map_mul, map_pow, hzR, zero_pow hn, zero_mul]
    norm_num
  have hOther : (ρ (x 1 - x 0) - ρ (x 2 - x 0)) * (ρ (y 1 - y 0) - ρ (y 2 - y 0)) ≠ 0 := by
    rw [← map_sub ρ, ← map_sub ρ, show (x 1 - x 0) - (x 2 - x 0) = x 1 - x 2 by ring,
      show (y 1 - y 0) - (y 2 - y 0) = y 1 - y 2 by ring, ← map_mul ρ]
    have hs : (x 1 - x 2) * (y 1 - y 2) = r 3 ^ 2 := hRad 3
    rw [hs, map_pow ρ]
    exact pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnits 3 (by decide) (by decide)))
  have hMap (e : Fin 6) : p (.inr (fourPairs e)) = (f (r e))⁻¹ := by
    have he : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
    have hs := q.signedDistance_eq_inverse_reducedReciprocal hij (he e)
    change s (q.signedLength e) = (p (.inr (fourPairs e)))⁻¹ at hs
    rw [hLength, hs, inv_inv]
  have h01 : w 0 1 = (Z ^ n * f (u : A))⁻¹ := by
    have h : w 0 1 = (f (r 0))⁻¹ := hMap 0
    rwa [hR₀, map_mul f, map_pow f] at h
  have h02 : w 0 2 = (Z ^ n * f (v : A))⁻¹ := by
    have h : w 0 2 = (f (r 1))⁻¹ := hMap 1
    rwa [hR₁, map_mul f, map_pow f] at h
  have h10 : w 1 0 = w 0 1 := q.reducedReciprocal_comm hij (by decide)
  have h20 : w 2 0 = w 0 2 := q.reducedReciprocal_comm hij (by decide)
  have hSq₀ : f (x 1 - x 0) * f (y 1 - y 0) = (Z ^ n * f (u : A)) ^ 2 := by
    rw [← map_mul f, hRad₀, hR₀, map_pow f, map_mul f, map_pow f]
  have hSq₁ : f (x 2 - x 0) * f (y 2 - y 0) = (Z ^ n * f (v : A)) ^ 2 := by
    rw [← map_mul f, hRad₁, hR₁, map_pow f, map_mul f, map_pow f]
  rcases opposite_circular_orientation_of_adjacent_zeros _ _ _ _ hZero₀ hZero₁ hOther with h | h
  · exact transverse_adjacent_positions_false f hf D d hD hz.ne_zero hzM hd m n hn u v x y V W w
      err (-err) h01 h02 h10 h20 hExterior h.1 h.2 hOpp hSq₀ hSq₁
      (fun a => (hLawX a).1) (fun a => (hLawY a).1) (fun a => (hLawX a).2) (fun a => (hLawY a).2)
  · exact transverse_adjacent_positions_false f hf D d hD hz.ne_zero hzM hd m n hn u v y x W V w
      (-err) err h01 h02 h10 h20 hExterior h.1 h.2 hOpp
      ((mul_comm _ _).trans hSq₀) ((mul_comm _ _).trans hSq₁)
      (fun a => (hLawY a).1) (fun a => (hLawX a).1) (fun a => (hLawY a).2) (fun a => (hLawX a).2)

end

end SaariVerification.NewtonianTrajectory
