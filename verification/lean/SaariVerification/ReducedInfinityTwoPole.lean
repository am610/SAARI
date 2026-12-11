import SaariVerification.InfinityTwoPoleLocal
import SaariVerification.ReducedCircularConservation
import SaariVerification.ReducedAdjacentReciprocals
import SaariVerification.ReducedCircularAcceleration
import SaariVerification.ReducedScaledCircularResidues

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators LaurentSeries

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 15000000 in
/-- A maximal-pole reference edge gives the circular Newton equations
in the Laurent chart of the transverse reduced phase field. -/
theorem reducedField_transverse_infinity_circular_chart_with_embedding
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let ρ := IsLocalRing.residue A
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ e, f (r e) = f z ^ n * g (q.signedLength e)) →
    (∃ v : Aˣ, f (v : A) = f z ^ n * g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))) →
    let K := IsLocalRing.ResidueField A
    ∃ (j : ℤ) (c : K⸨X⸩)
      (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K))
        (algebraMap ℂ K (q.moment t₀ : ℂ))
        (algebraMap ℂ K (-2 * Complex.I * (q.angular t₀ : ℂ))) (algebraMap ℂ K (q.potential t₀ : ℂ)))
      (x₀ y₀ : Fin 4 → K),
      (∀ l < j, c.coeff l = 0) ∧ c.coeff j ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (x₀ i)) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (y₀ i)) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (ρ (r e))) ∧
      (∀ e v, f v = g (q.signedLength e) → ρ v = 0 → ((S.edge e)⁻¹).order < 0) ∧
      ∃ h : F →ₐ[ℂ] K⸨X⸩,
        (∀ e, S.edge e = h (g (q.signedLength e))) ∧
        ∀ v : F, (∀ l < 0, (h v).coeff l = 0) ↔ v ∈ f.range := by
  intro F f g D ρ hReg hTrans hr hRef
  let v := q.reducedFieldCoordinate (i := i) (j := j)
  let η := algebraMap ℂ F Complex.I
  let ω := η * q.reducedFieldAngularRate (i := i) (j := j)
  let w (a b : Fin 4) := v (.inr (a, b))
  let ℓ (e : Fin 6) := g (q.signedLength e)
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z)
  obtain ⟨x, y, hx, hy, _, hX, hY, _⟩ :=
    q.reducedField_scaled_circular_residue_data hij ho hc ht₀ hcenter hI z hzρ n hn r hr hRef
  have hInv : f z ^ (-(n : ℤ)) * f z ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hz₀)]
  let X (a : Fin 4) := f z ^ (-(n : ℤ)) * f (x a)
  let Y (a : Fin 4) := f z ^ (-(n : ℤ)) * f (y a)
  have hPlus (a : Fin 4) : X a = v (.inl (0, a)) + η * v (.inl (1, a)) := by
    have he : f (x a) = f z ^ n * (v (.inl (0, a)) + Complex.I • v (.inl (1, a))) := hx a
    dsimp only [X]
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def]
  have hMinus (a : Fin 4) : Y a = v (.inl (0, a)) - η * v (.inl (1, a)) := by
    have he : f (y a) = f z ^ n * (v (.inl (0, a)) - Complex.I • v (.inl (1, a))) := hy a
    dsimp only [Y]
    rw [he, ← mul_assoc, hInv, one_mul, Algebra.smul_def]
  let P (c : F) := D c + ω * c
  let M (c : F) := D c + (-ω) * c
  have hDistinct : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hW (e : Fin 6) : (w (fourPairs e).1 (fourPairs e).2)⁻¹ = ℓ e :=
    (q.signedDistance_eq_inverse_reducedReciprocal hij (hDistinct e)).symm
  have hNZ (a b : Fin 4) (hab : a ≠ b) : w a b ≠ 0 := by
    rcases (fourPairs_exhaustive a b).resolve_left hab with ⟨e, he | he⟩
    · have hw := hW e
      rw [he] at hw
      exact fun h => (map_ne_zero_iff g g.injective).mpr (q.signedLength_ne_zero ht₀ e)
        (by simpa only [h, inv_zero] using hw.symm)
    · have hw := hW e
      rw [he, show w b a = w a b from q.reducedReciprocal_comm hij hab.symm] at hw
      exact fun h => (map_ne_zero_iff g g.injective).mpr (q.signedLength_ne_zero ht₀ e)
        (by simpa only [h, inv_zero] using hw.symm)
  have hU : ∀ t ∈ times, q.potential t = q.potential t₀ :=
    fun t ht => (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hPot : (∑ e, w (fourPairs e).1 (fourPairs e).2) = algebraMap ℂ F (q.potential t₀ : ℂ) := by
    have he := congrArg g (q.signedLength_inverse_sum ht₀ hU)
    have he' : ∀ e, g ((q.signedLength e)⁻¹) = w (fourPairs e).1 (fourPairs e).2 := by
      intro e
      rw [map_inv₀, ← show (w (fourPairs e).1 (fourPairs e).2)⁻¹ = g (q.signedLength e) from hW e, inv_inv]
    simpa only [map_sum, he', g.commutes] using he
  have hη : η ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hSq (a b : Fin 4) (hab : a ≠ b) : (X a - X b) * (Y a - Y b) = (w a b)⁻¹ ^ 2 := by
    have he : (v (.inl (0, a)) - v (.inl (0, b))) ^ 2 + (v (.inl (1, a)) - v (.inl (1, b))) ^ 2 =
        (g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b)))) ^ 2 :=
      q.reducedField_signedDistance_sq hij a b
    rw [show g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, b))) = (w a b)⁻¹ from
      q.signedDistance_eq_inverse_reducedReciprocal hij hab] at he
    simp only [hPlus, hMinus]
    linear_combination he - (v (.inl (1, a)) - v (.inl (1, b))) ^ 2 * hη
  obtain ⟨hM, hJ, _⟩ := q.reducedField_circular_covariant_invariants hij ho hc ht₀ hI Complex.I Complex.I_sq
  have hSym (a b : Fin 4) : w a b = w b a := by
    by_cases he : a = b
    · rw [he]
    · exact q.reducedReciprocal_comm hij he
  have hLength (e : Fin 6) : (w (fourPairs e).1 (fourPairs e).2)⁻¹ = f z ^ (-(n : ℤ)) * f (r e) := by
    rw [hW, hr, ← mul_assoc, hInv, one_mul]
  have hPX (a : Fin 4) : P (P (X a)) = ∑ b, (X b - X a) * w a b ^ 3 := by
    simp only [hPlus]
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ Complex.I Complex.I_sq a
  have hMY (a : Fin 4) : M (M (Y a)) = ∑ b, (Y b - Y a) * w a b ^ 3 := by
    have hη' : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have hYplus (d : Fin 4) : Y d = v (.inl (0, d)) + algebraMap ℂ F (-Complex.I) * v (.inl (1, d)) := by
      rw [hMinus, map_neg, neg_mul, sub_eq_add_neg]
    have hω' : algebraMap ℂ F (-Complex.I) * q.reducedFieldAngularRate (i := i) (j := j) = -ω := by
      rw [map_neg, neg_mul]
    simp only [M, hYplus, ← hω']
    exact q.reducedField_circular_covariant_acceleration hij ho hc ⟨t₀, ht₀⟩ (-Complex.I) hη' a
  have hCX : (∑ a, X a) = 0 := by
    simp only [X, ← Finset.mul_sum, ← map_sum f, hX, map_zero, mul_zero]
  have hCY : (∑ a, Y a) = 0 := by
    simp only [Y, ← Finset.mul_sum, ← map_sum f, hY, map_zero, mul_zero]
  have hMoment : (∑ a, X a * Y a) = algebraMap ℂ F (q.moment t₀ : ℂ) := by
    simpa only [hPlus, hMinus] using hM
  have hAng : (∑ a, (X a * M (Y a) - P (X a) * Y a)) =
      algebraMap ℂ F (-2 * Complex.I * (q.angular t₀ : ℂ)) := by
    simpa only [M, P, hPlus, hMinus] using hJ
  obtain ⟨j, c, S, hc, hc₀, hXTerm, hYTerm, hLTerm, hPole, hEmbedding⟩ :=
    exists_transverse_infinity_circular_chart_with_embedding (k := ℂ) D hz m u n ω x y r w
    (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)
    hReg hTrans hSym q.reducedField_reciprocal_diagonal hNZ hSq hLength hPX hMY hCX hCY hMoment hAng hPot
  refine ⟨j, c, S, ρ ∘ x, ρ ∘ y, hc, hc₀, hXTerm, hYTerm, hLTerm,
    fun e v hv hv₀ => hPole e v (hv.trans (hW e).symm) hv₀, ?_⟩
  obtain ⟨h, hLen, hRegular⟩ := hEmbedding
  refine ⟨h, fun e => (hLen e).trans (congrArg h (hW e)), hRegular⟩

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 15000000 in
/-- A maximal-pole reference edge gives the circular Newton equations
in the Laurent chart of the transverse reduced phase field. -/
theorem reducedField_transverse_infinity_circular_chart
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let ρ := IsLocalRing.residue A
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ e, f (r e) = f z ^ n * g (q.signedLength e)) →
    (∃ v : Aˣ, f (v : A) = f z ^ n * g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))) →
    let K := IsLocalRing.ResidueField A
    ∃ (j : ℤ) (c : K⸨X⸩)
      (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K))
        (algebraMap ℂ K (q.moment t₀ : ℂ))
        (algebraMap ℂ K (-2 * Complex.I * (q.angular t₀ : ℂ))) (algebraMap ℂ K (q.potential t₀ : ℂ)))
      (x₀ y₀ : Fin 4 → K),
      (∀ l < j, c.coeff l = 0) ∧ c.coeff j ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (x₀ i)) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (y₀ i)) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (ρ (r e))) ∧
      ∀ e v, f v = g (q.signedLength e) → ρ v = 0 → ((S.edge e)⁻¹).order < 0 := by
  intro F f g D ρ hReg hTrans hr hRef
  obtain ⟨j, c, S, x, y, hc, hc₀, hx, hy, hr, hPole, _⟩ :=
    q.reducedField_transverse_infinity_circular_chart_with_embedding hij
      ho hc ht₀ hcenter hI hz m u n hn r hReg hTrans hr hRef
  exact ⟨j, c, S, x, y, hc, hc₀, hx, hy, hr, hPole⟩

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 10000000 in
/-- In a maximal-pole reference frame, the reduced Newton equations
exclude a zero length at a transverse place with exactly two maximal poles. -/
theorem reducedField_infinite_two_poles_false
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    {z : A} (hz : Irreducible z) (m : ℤ) (u : Aˣ) (n : ℕ) (hn : 0 < n) (r : Fin 6 → A)
    (a b : Fin 6) (hab : a ≠ b) :
    let F := q.ReducedPhaseFunctionField i j
    let f := algebraMap A F
    let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let ρ := IsLocalRing.residue A
    (∀ t, f z ^ m * D (f t) ∈ f.range) → f z ^ m * D (f z) = f (u : A) →
    (∀ e, f (r e) = f z ^ n * g (q.signedLength e)) →
    (∃ v : Aˣ, f (v : A) = f z ^ n * g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))) →
    ρ (r a) ≠ 0 → (∀ e, e ≠ a → (ρ (r e) ≠ 0 ↔ e = b)) →
    (∃ e, ∃ v : A, f v = g (q.signedLength e) ∧ ρ v = 0) → False := by
  intro F f g D ρ hReg hTrans hr hRef ha hRest hZero
  let K := IsLocalRing.ResidueField A
  letI : CharZero K := Algebra.charZero_of_charZero ℂ K
  obtain ⟨j, c, S, x, y, hc', hc₀, hX, hY, hR, hPole⟩ := q.reducedField_transverse_infinity_circular_chart
    hij ho hc ht₀ hcenter hI hz m u n hn r hReg hTrans hr hRef
  have hI₀ : (q.moment t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne'
  obtain ⟨e, v, hv, hv₀⟩ := hZero
  exact S.two_maximal_poles_false (k := ℂ) c (-(n : ℤ)) j (neg_neg_of_pos (by exact_mod_cast hn)) hc' hc₀
    ((map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr hI₀) x y (ρ ∘ r)
    hX hY hR a b hab ha hRest ⟨e, hPole e v hv hv₀⟩

end

end SaariVerification.NewtonianTrajectory
