import SaariVerification.AdjacentHorizontalReduction
import SaariVerification.ReducedAdjacentTangential

/-!
The finite tangent adjacent collision exclusion in the reduced Newtonian field.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 250000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 9500000 in
/-- A finite tangent boundary with two adjacent zero lengths and a
    varying signed-length residue contradicts positive inertia. -/
theorem reducedField_finite_tangential_adjacent_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z) (m : ℕ) (c : A)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f z) = f (z * c))
    (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range)
    (hVar : ∃ (e : Fin 6) (a : A), IsUnit a ∧
      f a = f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f (r e))) :
    False := by
  obtain ⟨n, u, v, hn, hr₀, hr₁, hOpp, _, _⟩ :=
    q.reducedField_exists_finite_tangential_adjacent_orders hij ho hc ht₀ hI
      f hf z hz m c hPositions hRegular hTangent r hLength hZero hR
  let F := q.ReducedPhaseFunctionField i j
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := RatFunc F
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ F L
  let jB : A →+* B := (algebraMap (Polynomial A) B).comp Polynomial.C
  let zB := jB z
  let rB (e : Fin 6) := jB (r e)
  let uB := Units.map jB.toMonoidHom u
  let vB := Units.map jB.toMonoidHom v
  let ρ := IsLocalRing.residue B
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let w (a t : Fin 4) := b (p (.inr (a, t)))
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let Dtime := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let I : ℂ := (q.moment t₀ : ℂ)
  let U : ℂ := (q.potential t₀ : ℂ)
  let ext (e : Fin 4) := (![3, 2, 4, 5] : Fin 4 → Fin 6) e
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  obtain ⟨g, δ, E, x, y, hg, hLift, hScale, hE, hX, hY, hGeom⟩ :=
    q.reducedField_exists_regular_inertial_circular hij ho hc ht₀ hI f hf z hzF m hPositions hRegular
  have hJ (a : A) : g (jB a) = b (f a) := hLift a
  have hE' (a : F) : E (b a) = b (Dtime a) := hE a
  have hδ (a : A) : g (δ (jB a)) = b (f z ^ m * Dtime (f a)) := by
    rw [hScale, hJ, hE', map_mul, map_pow]
    rfl
  have hTangB : δ zB = zB * jB c := by
    apply hg
    change g (δ (jB z)) = g (jB z * jB c)
    rw [hδ, hTangent, ← hJ, map_mul, map_mul]
  have hSpanB : IsLocalRing.maximalIdeal B = Ideal.span {zB} :=
    local_polynomial_maximalIdeal_eq_span hz.maximalIdeal_eq
  have hzB : zB ≠ 0 := by
    intro hZ
    have h := hJ z
    change jB z = 0 at hZ
    rw [hZ, map_zero] at h
    exact hzF ((map_eq_zero_iff b b.injective).mp h.symm)
  have hScaleB (a : B) : g (δ a) = g zB ^ m * E (g a) := by
    change g (δ a) = g (jB z) ^ m * E (g a)
    rw [hJ]
    exact hScale a
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hInv (e : Fin 6) : p (.inr (fourPairs e)) = (f (r e))⁻¹ := by
    have h := q.signedDistance_eq_inverse_reducedReciprocal hij (hDistinct e)
    change s (q.signedLength e) = (p (.inr (fourPairs e)))⁻¹ at h
    rw [hLength, h, inv_inv]
  have hInvB (e : Fin 6) : w (fourPairs e).1 (fourPairs e).2 = (g (rB e))⁻¹ := by
    simpa only [w, rB, hJ, map_inv₀] using congrArg b (hInv e)
  have hExterior (a t : Fin 4) (ht : (a, t) ∉
      ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4))) :
      w a t ∈ g.toRingHom.range := by
    obtain ⟨a₀, ha₀⟩ := hR a t ht
    exact ⟨jB a₀, (hJ a₀).trans (congrArg b ha₀)⟩
  have hUnit (e : Fin 4) : IsUnit (rB (ext e)) := by
    have hExt : ∀ e : Fin 4, fourPairs (ext e) ∉
        ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) := by decide
    obtain ⟨a, ha⟩ := hExterior (fourPairs (ext e)).1 (fourPairs (ext e)).2 (hExt e)
    change g a = w (fourPairs (ext e)).1 (fourPairs (ext e)).2 at ha
    rw [hInvB] at ha
    have hNZ : g (rB (ext e)) ≠ 0 := by
      rw [show g (rB (ext e)) = b (f (r (ext e))) from hJ _, hLength]
      exact (map_ne_zero_iff (b.comp s) (b.injective.comp s.injective)).mpr
        (q.signedLength_ne_zero ht₀ (ext e))
    have hOne : rB (ext e) * a = 1 := by
      apply hg
      rw [map_mul, map_one, ha, mul_inv_cancel₀ hNZ]
    exact ⟨⟨rB (ext e), a, hOne, (mul_comm _ _).trans hOne⟩, rfl⟩
  have hSq (e : Fin 6) : rB e ^ 2 =
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2) := by
    apply hg
    simp only [map_mul, map_sub, map_pow, hGeom, rB, hJ, hLength]
    simpa only [p, s, signedLength, map_add, map_sub, map_pow] using
      (congrArg b (q.reducedField_signedDistance_sq hij (fourPairs e).1 (fourPairs e).2)).symm
  have hInertia : (∑ e, (rB e) ^ 2) = 4 * algebraMap ℂ B I := by
    apply hg
    rw [map_mul, map_ofNat, g.commutes]
    simp only [map_sum, map_pow, rB, hJ, hLength]
    have hConst : ((4 * q.moment t₀ : ℝ) : ℂ) = 4 * I := by push_cast; rfl
    have hh := q.signedLength_inertia hcenter hI
    rw [hConst] at hh
    simpa only [map_sum, map_pow, map_mul, map_ofNat, AlgHom.commutes] using congrArg (b.comp s) hh
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  let inv (e : Fin 6) := (g (rB e))⁻¹
  have hPotential : (∑ e, inv e) = algebraMap ℂ L U := by
    simpa only [inv, rB, hJ, hLength, map_sum, map_inv₀, AlgHom.commutes, AlgHom.comp_apply] using
      congrArg (b.comp s) (q.signedLength_inverse_sum ht₀ hU)
  have hSum : (inv 0 + inv 1) + (∑ e, inv (ext e)) = algebraMap ℂ L U := by
    rw [← hPotential]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ext]
    change (inv 0 + inv 1) + (inv 3 + (inv 2 + (inv 4 + inv 5))) =
      inv 0 + (inv 1 + (inv 2 + (inv 3 + (inv 4 + inv 5))))
    abel
  have hRest : (∑ e, inv (ext e)) ∈ g.toRingHom.range := by
    apply g.toRingHom.range.sum_mem
    intro e _
    let v := (hUnit e).unit
    have hv : (v : B) = rB (ext e) := (hUnit e).unit_spec
    exact ⟨(↑v⁻¹ : B), by rw [map_units_inv, hv]; rfl⟩
  have hSing : inv 0 + inv 1 ∈ g.toRingHom.range := by
    rw [eq_sub_of_add_eq hSum]
    exact g.toRingHom.range.sub_mem ⟨algebraMap ℂ B U, g.commutes U⟩ hRest
  obtain ⟨cB, hcB⟩ := hSing
  change g cB = inv 0 + inv 1 at hcB
  have hcU : g cB + (∑ e, inv (ext e)) = algebraMap ℂ L U := by
    rw [hcB]
    exact hSum
  have hR₀ : rB 0 = zB ^ n * (uB : B) := by
    change jB (r 0) = _
    rw [hr₀, map_mul, map_pow]
    rfl
  have hR₁ : rB 1 = zB ^ n * (vB : B) := by
    change jB (r 1) = _
    rw [hr₁, map_mul, map_pow]
    rfl
  have hOppB : ρ (vB : B) = -ρ (uB : B) := by
    apply eq_neg_of_add_eq_zero_left
    change ρ (jB (v : A)) + ρ (jB (u : A)) = 0
    rw [← map_add, ← map_add]
    exact (local_polynomial_residue_C_eq_zero _).mpr (by rw [map_add, hOpp, neg_add_cancel])
  have hVarB : ∃ e, ρ (δ (rB e)) ≠ 0 := by
    obtain ⟨e, a, ha, ht⟩ := hVar
    refine ⟨e, ?_⟩
    have hCoeff : δ (rB e) = jB a := by
      apply hg
      change g (δ (jB (r e))) = g (jB a)
      rw [hδ, hJ, ht]
    rw [hCoeff]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (ha.map jB)
  have hzρ : ρ zB = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    (hSpanB.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hSquareDiff (e : Fin 6) (a t : Fin 4) (he : fourPairs e = (t, a)) :
      ρ (x a - x t) * ρ (y a - y t) = (ρ (rB e)) ^ 2 := by
    rw [← map_mul, ← map_pow]
    apply congrArg ρ
    have hh := hSq e
    rw [he] at hh
    linear_combination -hh
  have hZero₀ : ρ (x 1 - x 0) * ρ (y 1 - y 0) = 0 := by
    rw [hSquareDiff 0 1 0 (by decide), hR₀, map_mul, map_pow, hzρ, zero_pow hn, zero_mul]
    norm_num
  have hZero₁ : ρ (x 2 - x 0) * ρ (y 2 - y 0) = 0 := by
    rw [hSquareDiff 1 2 0 (by decide), hR₁, map_mul, map_pow, hzρ, zero_pow hn, zero_mul]
    norm_num
  have hNonzero : (ρ (x 1 - x 0) - ρ (x 2 - x 0)) *
      (ρ (y 1 - y 0) - ρ (y 2 - y 0)) ≠ 0 := by
    rw [← map_sub, ← map_sub, show (x 1 - x 0) - (x 2 - x 0) = x 1 - x 2 by ring,
      show (y 1 - y 0) - (y 2 - y 0) = y 1 - y 2 by ring, ← map_mul]
    have h₃ : (x 1 - x 2) * (y 1 - y 2) = (rB 3) ^ 2 := (hSq 3).symm
    rw [h₃, map_pow]
    exact pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hUnit 0))
  have hSym₀ : w 1 0 = w 0 1 := congrArg b (q.reducedReciprocal_comm hij (by decide))
  have hSym₁ : w 2 0 = w 0 2 := congrArg b (q.reducedReciprocal_comm hij (by decide))
  have hMoment : I ≠ 0 := Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne'
  rcases opposite_circular_orientation_of_adjacent_zeros _ _ _ _ hZero₀ hZero₁ hNonzero with h | h
  · exact hMoment (adjacent_tangent_inertial_bounds g hg E δ hzB hSpanB m n hn hScaleB
      (jB c) hTangB x y w hX hY uB vB rB (hInvB 0) (hInvB 1) hSym₀ hSym₁ hExterior
      hR₀ hR₁ hSq I U hInertia cB hcB h.1 h.2 hOppB hUnit hcU hVarB).2
  · exact hMoment (adjacent_tangent_inertial_bounds g hg E δ hzB hSpanB m n hn hScaleB
      (jB c) hTangB y x w hY hX uB vB rB (hInvB 0) (hInvB 1) hSym₀ hSym₁ hExterior
      hR₀ hR₁ (fun e => (hSq e).trans (mul_comm _ _)) I U hInertia cB hcB h.1 h.2 hOppB hUnit hcU hVarB).2

/-- The order bound for the two adjacent lengths at a finite tangent boundary. -/
theorem reducedField_finite_tangential_adjacent_order_ge (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z) (m : ℕ) (c : A)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f z) = f (z * c))
    (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range)
    (hVar : ∃ (e : Fin 6) (a : A), IsUnit a ∧
      f a = f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f (r e))) :
    ∃ (n : ℕ) (u v : Aˣ), n ≠ 0 ∧ r 0 = z ^ n * (u : A) ∧ r 1 = z ^ n * (v : A) ∧
      IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) ∧
      z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 ∧ 6 * n ≤ 2 * m := by
  exact (q.reducedField_finite_tangential_adjacent_false hij ho hc ht₀ hcenter hI
    f hf z hz m c hPositions hRegular hTangent r hLength hZero hR hVar).elim

end

end SaariVerification.NewtonianTrajectory
