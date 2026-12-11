import SaariVerification.AdjacentTangentialDynamics
import SaariVerification.FiniteBinaryBoundary
import SaariVerification.FiniteBoundaryInertial
import SaariVerification.ReducedFrameBoundary

/-!
The adjacent-edge time-pole bound for a finite tangential boundary
of the actual reduced four-body field.
-/
namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 250000

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 6500000 in
/-- At a finite tangential boundary with exactly two adjacent
    singular reciprocal lengths, their common order (n) and the
    time pole order (m) satisfy (5n<2m). -/
theorem reducedField_finite_tangential_adjacent_order (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : f z ≠ 0) (hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z})
    (m n : ℕ) (hn : n ≠ 0) (c : A) (u v r : Aˣ)
    (hPositions : let p := q.reducedFieldCoordinate (i := i) (j := j)
      ∀ a, p (.inl (0, a)) ∈ f.toRingHom.range ∧ p (.inl (1, a)) ∈ f.toRingHom.range)
    (hRegular : let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
      ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij (f z) = f (z * c))
    (h01 : q.reducedFieldCoordinate (i := i) (j := j) (.inr (0, 1)) =
      (f z ^ n * f (u : A))⁻¹)
    (h02 : q.reducedFieldCoordinate (i := i) (j := j) (.inr (0, 2)) =
      (f z ^ n * f (v : A))⁻¹)
    (h12 : q.reducedFieldCoordinate (i := i) (j := j) (.inr (1, 2)) = (f (r : A))⁻¹)
    (hR : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range)
    (hOpp : IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A)) : 5 * n < 2 * m := by
  let F := q.ReducedPhaseFunctionField i j
  let B := Localization.AtPrime (polynomialResidueIdeal A)
  let L := RatFunc F
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let Dtime := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let b := algebraMap F L
  let jB : A →+* B := (algebraMap (Polynomial A) B).comp Polynomial.C
  let zB := jB z
  let ρ := IsLocalRing.residue B
  let w (a d : Fin 4) := b (p (.inr (a, d)))
  let uB := Units.map jB.toMonoidHom u
  let vB := Units.map jB.toMonoidHom v
  obtain ⟨g, δ, E, x, y, hg, hLift, hδ, hE, hX, hY, hGeom⟩ :=
    q.reducedField_exists_regular_inertial_circular hij ho hc ht₀ hI f hf z hz m hPositions hRegular
  have hJ (a : A) : g (jB a) = b (f a) := hLift a
  have hzB : g zB ≠ 0 := by
    change g (jB z) ≠ 0
    rw [hJ]
    exact (map_ne_zero_iff b b.injective).mpr hz
  have hSpanB : IsLocalRing.maximalIdeal B = Ideal.span {zB} :=
    local_polynomial_maximalIdeal_eq_span hSpan
  have hzM : zB ∈ IsLocalRing.maximalIdeal B := by
    rw [hSpanB]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hTangB : δ zB = zB * jB c := by
    apply hg
    change g (δ (jB z)) = g (jB z * jB c)
    calc
      _ = b (f z) ^ m * E (g (jB z)) := hδ _
      _ = b (f z ^ m * Dtime (f z)) := by
        have hE₀ : E (b (f z)) = b (Dtime (f z)) := hE (f z)
        rw [hJ, hE₀, map_mul, map_pow]
      _ = b (f (z * c)) := congrArg b hTangent
      _ = _ := by simp only [map_mul, hJ]
  have hStable {a : B} (ha : a ∈ IsLocalRing.maximalIdeal B) :
      δ a ∈ IsLocalRing.maximalIdeal B := by
    rw [hSpanB, Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨a, rfl⟩ := ha
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hTangB]
    exact dvd_add (dvd_mul_right _ _) (by rw [mul_left_comm]; exact dvd_mul_right _ _)
  obtain ⟨d, hd⟩ := exists_residue_derivation δ hStable
  have hScale (a : B) : g (δ a) = g zB ^ (m : ℤ) * E (g a) := by
    change g (δ a) = g (jB z) ^ (m : ℤ) * E (g a)
    rw [hJ, zpow_natCast]
    exact hδ a
  have hRec₁ : w 0 1 = (g zB ^ n * g (uB : B))⁻¹ := by
    change b (p (.inr (0, 1))) = (g (jB z) ^ n * g (jB (u : A)))⁻¹
    rw [hJ, hJ, ← map_pow, ← map_mul, ← map_inv₀]
    exact congrArg b h01
  have hRec₂ : w 0 2 = (g zB ^ n * g (vB : B))⁻¹ := by
    change b (p (.inr (0, 2))) = (g (jB z) ^ n * g (jB (v : A)))⁻¹
    rw [hJ, hJ, ← map_pow, ← map_mul, ← map_inv₀]
    exact congrArg b h02
  have hSym₁ : w 1 0 = w 0 1 :=
    congrArg b (q.reducedReciprocal_comm hij (by decide : (1 : Fin 4) ≠ 0))
  have hSym₂ : w 2 0 = w 0 2 :=
    congrArg b (q.reducedReciprocal_comm hij (by decide : (2 : Fin 4) ≠ 0))
  have hExterior (a d : Fin 4)
      (h : (a, d) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4))) :
      w a d ∈ g.toRingHom.range := by
    obtain ⟨a₀, ha₀⟩ := hR a d h
    exact ⟨jB a₀, (hJ a₀).trans (congrArg b ha₀)⟩
  have hSq (a d : Fin 4) (had : a ≠ d) (l : A) (hl : p (.inr (a, d)) = (f l)⁻¹) :
      (x a - x d) * (y a - y d) = (jB l) ^ 2 := by
    apply hg
    simp only [map_mul, map_sub, map_pow, hJ]
    rw [hGeom a d]
    have h := q.reducedField_signedDistance_sq hij a d
    change ((p (.inl (0, a)) - p (.inl (0, d))) ^ 2 +
      (p (.inl (1, a)) - p (.inl (1, d))) ^ 2) =
        (q.signedDistanceFieldToReducedPhaseFunctionField hij
          (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, d)))) ^ 2 at h
    rw [q.signedDistance_eq_inverse_reducedReciprocal hij had] at h
    change ((p (.inl (0, a)) - p (.inl (0, d))) ^ 2 +
      (p (.inl (1, a)) - p (.inl (1, d))) ^ 2) = (p (.inr (a, d)))⁻¹ ^ 2 at h
    rw [hl, inv_inv] at h
    simpa only [map_add, map_sub, map_pow] using congrArg b h
  have hSq₁ : (x 1 - x 0) * (y 1 - y 0) = (zB ^ n * (uB : B)) ^ 2 := by
    calc
      _ = (x 0 - x 1) * (y 0 - y 1) := by ring
      _ = (jB (z ^ n * (u : A))) ^ 2 := hSq 0 1 (by decide) _ (by
        simpa only [map_mul, map_pow] using h01)
      _ = _ := by simp only [map_mul, map_pow]; rfl
  have hSq₂ : (x 2 - x 0) * (y 2 - y 0) = (zB ^ n * (vB : B)) ^ 2 := by
    calc
      _ = (x 0 - x 2) * (y 0 - y 2) := by ring
      _ = (jB (z ^ n * (v : A))) ^ 2 := hSq 0 2 (by decide) _ (by
        simpa only [map_mul, map_pow] using h02)
      _ = _ := by simp only [map_mul, map_pow]; rfl
  have hSq₃ : (x 1 - x 2) * (y 1 - y 2) = (jB (r : A)) ^ 2 :=
    hSq 1 2 (by decide) (r : A) h12
  have hz₀ : ρ zB = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hZero₁ : ρ (x 1 - x 0) * ρ (y 1 - y 0) = 0 := by
    simpa only [map_mul, map_pow, hz₀, zero_pow hn, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      using congrArg ρ hSq₁
  have hZero₂ : ρ (x 2 - x 0) * ρ (y 2 - y 0) = 0 := by
    simpa only [map_mul, map_pow, hz₀, zero_pow hn, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      using congrArg ρ hSq₂
  have hNonzero₃ : (ρ (x 1 - x 0) - ρ (x 2 - x 0)) *
      (ρ (y 1 - y 0) - ρ (y 2 - y 0)) ≠ 0 := by
    have hr : ρ (jB (r : A)) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (r.isUnit.map jB)
    rw [← map_sub, ← map_sub]
    rw [show (x 1 - x 0) - (x 2 - x 0) = x 1 - x 2 by ring,
      show (y 1 - y 0) - (y 2 - y 0) = y 1 - y 2 by ring, ← map_mul, hSq₃, map_pow]
    exact pow_ne_zero _ hr
  have hOppB : ρ (vB : B) = -ρ (uB : B) := by
    apply eq_neg_of_add_eq_zero_left
    change ρ (jB (v : A)) + ρ (jB (u : A)) = 0
    rw [← map_add, ← map_add]
    apply (local_polynomial_residue_C_eq_zero ((v : A) + (u : A))).mpr
    rw [map_add, hOpp, neg_add_cancel]
  have hL (a d : Fin 4) (l : Bˣ)
      (h : (x a - x d) * (y a - y d) = (zB ^ n * (l : B)) ^ 2) :
      g (x a - x d) * g (y a - y d) = (g zB ^ n * g (l : B)) ^ 2 := by
    simpa only [map_mul, map_pow] using congrArg g h
  rcases opposite_circular_orientation_of_adjacent_zeros _ _ _ _ hZero₁ hZero₂ hNonzero₃ with h | h
  · exact adjacent_tangential_order_of_inertial_lengths g hg E δ hzB hzM m n hn hScale
      (jB c) hTangB d hd x y w hX hY uB vB hRec₁ hRec₂ hSym₁ hSym₂ hExterior
      (hL 1 0 uB hSq₁) (hL 2 0 vB hSq₂) h.1 h.2 hOppB
  · exact adjacent_tangential_order_of_inertial_lengths g hg E δ hzB hzM m n hn hScale
      (jB c) hTangB d hd y x w hY hX uB vB hRec₁ hRec₂ hSym₁ hSym₂ hExterior
      ((mul_comm _ _).trans (hL 1 0 uB hSq₁)) ((mul_comm _ _).trans (hL 2 0 vB hSq₂)) h.1 h.2 hOppB

set_option maxHeartbeats 4300000 in
/-- The finite adjacent lengths have equal positive order and opposite
    signed residues when the other reciprocal lengths are regular. -/
theorem reducedField_exists_finite_adjacent_orders (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (hf : Function.Injective f)
    (z : A) (hz : Irreducible z)
    (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hExterior : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range) :
    ∃ (n : ℕ) (u v : Aˣ), n ≠ 0 ∧ r 0 = z ^ n * (u : A) ∧ r 1 = z ^ n * (v : A) ∧
      IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) ∧
      z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 := by
  let F := q.ReducedPhaseFunctionField i j
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let T : Finset (Fin 6) := {0, 1}
  let w (e : Fin 6) := (f (r e))⁻¹
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hInv (e : Fin 6) : p (.inr (fourPairs e)) = w e := by
    have h := q.signedDistance_eq_inverse_reducedReciprocal hij (hDistinct e)
    change s (q.signedLength e) = (p (.inr (fourPairs e)))⁻¹ at h
    change p (.inr (fourPairs e)) = (f (r e))⁻¹
    rw [hLength, h, inv_inv]
  have hNonzero (e : Fin 6) : r e ≠ 0 := by
    intro he
    have h := hLength e
    rw [he, map_zero] at h
    exact q.signedLength_ne_zero ht₀ e ((map_eq_zero_iff s s.injective).mp h.symm)
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  let U := algebraMap ℂ F (q.potential t₀ : ℂ)
  have hSum : (∑ e, w e) = U := by
    simpa only [w, U, hLength, map_inv₀, map_sum, AlgHom.commutes] using
      congrArg s (q.signedLength_inverse_sum ht₀ hU)
  let exterior := ∑ e ∈ Finset.univ \ T, w e
  have hRest : exterior ∈ f.toRingHom.range := by
    apply f.toRingHom.range.sum_mem
    intro e he
    have hPairs : ∀ e : Fin 6, e ∉ ({0, 1} : Finset (Fin 6)) →
        fourPairs e ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) := by decide
    have h := hExterior (fourPairs e).1 (fourPairs e).2 (hPairs e (Finset.mem_sdiff.mp he).2)
    exact hInv e ▸ h
  have hPart : exterior + (∑ e ∈ T, w e) = U :=
    (Finset.sum_sdiff (Finset.subset_univ T)).trans hSum
  have hTwo : w 0 + w 1 = U - exterior := by
    have h : (∑ e ∈ T, w e) = U - exterior :=
      eq_sub_of_add_eq ((add_comm _ _).trans hPart)
    simpa [T] using h
  have hPotential : (f (r 0))⁻¹ + (f (r 1))⁻¹ ∈ f.toRingHom.range := by
    change w 0 + w 1 ∈ f.toRingHom.range
    rw [hTwo]
    exact f.toRingHom.range.sub_mem ⟨algebraMap ℂ A (q.potential t₀ : ℂ), f.commutes _⟩ hRest
  obtain ⟨n, u, v, hn, h₁, h₂, hOpp⟩ :=
    binary_boundary_common_order f.toRingHom hf hz (hNonzero 0) (hNonzero 1) hZero hPotential
  have hDiv : z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 :=
    binary_boundary_unit_square_difference_dvd f.toRingHom hf hz.ne_zero n u v (by
      rw [← h₁, ← h₂]
      exact hPotential)
  exact ⟨n, u, v, hn, h₁, h₂, hOpp, hDiv⟩

set_option maxHeartbeats 4500000 in
/-- At a finite tangent divisor whose only singular reciprocal
    lengths are on edges 01 and 02, constancy of potential forces a
    common positive length order and the strict time-pole bound. -/
theorem reducedField_exists_finite_tangential_adjacent_orders (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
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
    (hExterior : ∀ a b, (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range) :
    ∃ (n : ℕ) (u v : Aˣ), n ≠ 0 ∧ r 0 = z ^ n * (u : A) ∧ r 1 = z ^ n * (v : A) ∧
      IsLocalRing.residue A (v : A) = -IsLocalRing.residue A (u : A) ∧
      z ^ n ∣ (u : A) ^ 2 - (v : A) ^ 2 ∧ 5 * n < 2 * m := by
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let w (e : Fin 6) := (f (r e))⁻¹
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hInv (e : Fin 6) : p (.inr (fourPairs e)) = w e := by
    have h := q.signedDistance_eq_inverse_reducedReciprocal hij (hDistinct e)
    change s (q.signedLength e) = (p (.inr (fourPairs e)))⁻¹ at h
    change p (.inr (fourPairs e)) = (f (r e))⁻¹
    rw [hLength, h, inv_inv]
  have hNonzero (e : Fin 6) : r e ≠ 0 := by
    intro he
    have h := hLength e
    rw [he, map_zero] at h
    exact q.signedLength_ne_zero ht₀ e ((map_eq_zero_iff s s.injective).mp h.symm)
  obtain ⟨n, u, v, hn, h₁, h₂, hOpp, hDiv⟩ :=
    q.reducedField_exists_finite_adjacent_orders hij ho hc ht₀ hI f hf z hz r hLength hZero hExterior
  have h01 : p (.inr (0, 1)) = (f z ^ n * f (u : A))⁻¹ := by
    have h : p (.inr (0, 1)) = (f (r 0))⁻¹ := hInv 0
    rw [h₁, map_mul, map_pow] at h
    exact h
  have h02 : p (.inr (0, 2)) = (f z ^ n * f (v : A))⁻¹ := by
    have h : p (.inr (0, 2)) = (f (r 1))⁻¹ := hInv 1
    rw [h₂, map_mul, map_pow] at h
    exact h
  have h12 : p (.inr (1, 2)) = (f (r 3))⁻¹ := hInv 3
  have hRec12 : (f (r 3))⁻¹ ∈ f.toRingHom.range := h12 ▸ hExterior 1 2 (by decide)
  obtain ⟨t, ht⟩ := hRec12
  have hProd : r 3 * t = 1 := by
    apply hf
    have hm : f (r 3) ≠ 0 := (map_ne_zero_iff f hf).mpr (hNonzero 3)
    change f t = (f (r 3))⁻¹ at ht
    rw [map_mul, ht, mul_inv_cancel₀ hm, map_one]
  have hUnit : IsUnit (r 3) := ⟨⟨r 3, t, hProd, (mul_comm t (r 3)).trans hProd⟩, rfl⟩
  have h12' : p (.inr (1, 2)) = (f (hUnit.unit : A))⁻¹ := by
    simpa only [hUnit.unit_spec] using h12
  exact ⟨n, u, v, hn, h₁, h₂, hOpp, hDiv,
    q.reducedField_finite_tangential_adjacent_order hij ho hc ht₀ hI f hf z
      ((map_ne_zero_iff f hf).mpr hz.ne_zero) hz.maximalIdeal_eq m n hn c u v hUnit.unit
      hPositions hRegular hTangent h01 h02 h12' hExterior hOpp⟩

end

end SaariVerification.NewtonianTrajectory
