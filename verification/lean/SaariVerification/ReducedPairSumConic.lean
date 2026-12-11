import SaariVerification.PairSumConicField
import SaariVerification.PairSumConicConstants
import SaariVerification.OrbitPartialPotentials

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.signedDistanceIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15000000 in
/-- Common positive complementary potentials and a constant total
signed length force all six signed lengths to be constant. -/
theorem signedLengths_constant_of_common_complementaryPotential
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hcenter : q.IsCentered)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (C S : ℝ) (hC : 0 < C)
    (hPartial : ∀ j, q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C : ℂ))
    (hSum : algebraMap ℂ q.SignedDistanceField (C : ℂ) * ∑ e, q.signedLength e =
      algebraMap ℂ q.SignedDistanceField (S : ℂ)) :
    ∀ e, q.signedLength e ∈ (algebraMap ℂ q.SignedDistanceField).range := by
  classical
  let K := q.SignedDistanceField
  let A := q.SignedDistanceCoordinateRing
  let m := algebraMap ℂ K
  let f := IsScalarTower.toAlgHom ℂ A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  letI : CharZero K := Algebra.charZero_of_charZero ℂ K
  let c := m (C : ℂ)
  let a (j : Fin 3) : Fin 6 := ⟨j.val, by omega⟩
  let b (j : Fin 3) : Fin 6 := ⟨5 - j.val, by omega⟩
  let r (j : Fin 3) := c * q.signedLength (a j)
  let s (j : Fin 3) := c * q.signedLength (b j)
  let X (j : Fin 3) := r j + s j
  let Q : ℝ := 4 * C ^ 2 * q.moment t₀ + 2 * S
  have hc : c ≠ 0 := (map_ne_zero_iff m m.injective).mpr (Complex.ofReal_ne_zero.mpr hC.ne')
  have hRec (j : Fin 3) : c * (q.signedLength (a j) * q.signedLength (b j)) =
      q.signedLength (a j) + q.signedLength (b j) := by
    have h := hPartial j
    change (q.signedLength (a j))⁻¹ + (q.signedLength (b j))⁻¹ = c at h
    rw [← h]
    field_simp [q.signedLength_ne_zero ht₀ (a j), q.signedLength_ne_zero ht₀ (b j)]
    ring
  have hProd (j : Fin 3) : r j * s j = X j := by
    dsimp only [r, s, X]
    linear_combination c * hRec j
  have hS : X 0 + X 1 + X 2 = m (S : ℂ) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hSum
    change c * (q.signedLength (a 0) + (q.signedLength (a 1) + (q.signedLength (a 2) +
      (q.signedLength (b 2) + (q.signedLength (b 1) + q.signedLength (b 0)))))) = _ at hSum
    dsimp only [X, r, s]
    linear_combination hSum
  have hQ : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = m (Q : ℂ) := by
    have h := q.signedLength_inertia hcenter hI
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    change (q.signedLength (a 0)) ^ 2 + ((q.signedLength (a 1)) ^ 2 + ((q.signedLength (a 2)) ^ 2 +
      ((q.signedLength (b 2)) ^ 2 + ((q.signedLength (b 1)) ^ 2 + (q.signedLength (b 0)) ^ 2)))) = _ at h
    have hProd' (j : Fin 3) : r j * s j = r j + s j := hProd j
    change (r 0 + s 0) + (r 1 + s 1) + (r 2 + s 2) = _ at hS
    dsimp only [Q, X]
    have hGround : m ((4 * q.moment t₀ : ℝ) : ℂ) = 4 * m (q.moment t₀ : ℂ) := by
      rw [Complex.ofReal_mul, show ((4 : ℝ) : ℂ) = 4 by norm_num, map_mul, map_ofNat]
    change _ = m ((4 * q.moment t₀ : ℝ) : ℂ) at h
    rw [hGround] at h
    push_cast
    simp only [map_add, map_mul, map_pow, map_ofNat, ← show m (C : ℂ) = c from rfl]
    dsimp only [r, s] at hProd' hS ⊢
    linear_combination c ^ 2 * h + 2 * hS + 2 * hProd' 0 + 2 * hProd' 1 + 2 * hProd' 2
  intro edge
  by_contra hEdge
  have hNC : X 0 ∉ m.range := by
    intro h0
    obtain ⟨h1, h2⟩ := conic_other_coordinates_constant (k := ℂ) (X 0) (X 1) (X 2) S Q hS hQ h0
    have hAll (j : Fin 3) : X j ∈ m.range := by
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have hBoth (j : Fin 3) := normalized_pair_constants_of_constant_sum (k := ℂ) (r j) (s j) (hProd j) (hAll j)
    have hLabel : ∀ e : Fin 6, ∃ j : Fin 3, a j = e ∨ b j = e := by decide
    obtain ⟨j, hj | hj⟩ := hLabel edge
    · obtain ⟨v, hv⟩ := (hBoth j).1
      apply hEdge
      refine ⟨v / (C : ℂ), ?_⟩
      rw [map_div₀]
      change m v / c = q.signedLength edge
      rw [hv]
      dsimp only [r]
      rw [hj, mul_comm, mul_div_cancel_right₀ _ hc]
    · obtain ⟨v, hv⟩ := (hBoth j).2
      apply hEdge
      refine ⟨v / (C : ℂ), ?_⟩
      rw [map_div₀]
      change m v / c = q.signedLength edge
      rw [hv]
      dsimp only [s]
      rw [hj, mul_comm, mul_div_cancel_right₀ _ hc]
  have hNCAll (j : Fin 3) : X j ∉ m.range := by
    fin_cases j
    · exact hNC
    · intro hj
      exact hNC (conic_other_coordinates_constant (k := ℂ) (X 1) (X 0) (X 2) S Q
        (by linear_combination hS) (by linear_combination hQ) hj).1
    · intro hj
      exact hNC (conic_other_coordinates_constant (k := ℂ) (X 2) (X 0) (X 1) S Q
        (by linear_combination hS) (by linear_combination hQ) hj).1
  have hXne : X 0 ≠ X 1 := fun h => hNC (conic_equal_coordinate_constant (k := ℂ)
    (X 0) (X 1) (X 2) S Q hS hQ h)
  have hUnequal (j : Fin 3) : q.signedLength (a j) ≠ q.signedLength (b j) := by
    intro h
    have he : r j = s j := congrArg (c * ·) h
    have hTwo : (r j - 1) ^ 2 = 1 := by
      have hh := hProd j
      change r j * s j = r j + s j at hh
      rw [← he] at hh
      linear_combination hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hTwo.trans (one_pow 2).symm) with h0 | h0
    · apply hNCAll j
      refine ⟨4, ?_⟩
      change m 4 = r j + s j
      rw [map_ofNat, ← he]
      linear_combination -2 * h0
    · apply hNCAll j
      refine ⟨0, ?_⟩
      change m 0 = r j + s j
      rw [map_zero, ← he]
      have hz : r j = 0 := by linear_combination h0
      rw [hz, add_zero]
  let E := q.signedEdge
  let h (j : Fin 3) := algebraMap ℂ A (C : ℂ) * (E (a j) + E (b j))
  let d (j : Fin 3) := E (a j) - E (b j)
  have hE (e : Fin 6) : f (E e) = q.signedLength e := rfl
  have hH (j : Fin 3) : f (h j) = X j := by
    simp only [h, map_mul, f.commutes, map_add, hE, X, r, s, c, m]
    ring
  have hD (j : Fin 3) : d j ≠ 0 := by
    intro hj
    have he := congrArg f hj
    simp only [d, map_sub, hE, map_zero] at he
    exact hUnequal j (sub_eq_zero.mp he)
  have hHne : h 0 - h 1 ≠ 0 := fun he =>
    hXne ((hH 0).symm.trans ((congrArg f (sub_eq_zero.mp he)).trans (hH 1)))
  have hNonzero : d 0 * d 1 * d 2 * (h 0 - h 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hD 0) (hD 1)) (hD 2)) hHne
  obtain ⟨t, ht, hVal⟩ : ∃ t, ∃ ht : t ∈ times,
      q.evalSignedCoordinateRing t ht (d 0 * d 1 * d 2 * (h 0 - h 1)) ≠ 0 := by
    by_contra! he
    apply hNonzero
    apply q.signedCoordinateRing_ext
    intro t ht
    rw [map_zero]
    exact he t ht
  let g := q.evalSignedCoordinateRing t ht
  have hScalar (u : ℂ) : g (algebraMap ℂ A u) = u := g.commutes u
  have he (j : Fin 6) : g (E j) = (q.fourDistance t j : ℂ) := q.eval_signedEdge t ht j
  let p (j : Fin 3) := C * (q.fourDistance t (a j) + q.fourDistance t (b j))
  have hp (j : Fin 3) : g (h j) = (p j : ℂ) := by
    simp only [h, p, map_mul, map_add, hScalar, he, Complex.ofReal_mul, Complex.ofReal_add]
  have hVal' : g (d 0) * g (d 1) * g (d 2) * (g (h 0) - g (h 1)) ≠ 0 := by
    simpa only [g, map_mul, map_sub] using hVal
  have hDif (j : Fin 3) : g (d j) ≠ 0 := by
    have he₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hVal')
    fin_cases j
    · exact left_ne_zero_of_mul he₁
    · exact right_ne_zero_of_mul he₁
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul hVal')
  have hpNe : p 0 ≠ p 1 := by
    intro he
    exact (right_ne_zero_of_mul hVal') (sub_eq_zero.mpr (by rw [hp, hp, he]))
  have hpPos (j : Fin 3) : 4 < p j := by
    have hEq : algebraMap ℂ A (C : ℂ) * (E (a j) * E (b j)) = E (a j) + E (b j) := by
      apply hf
      simpa only [map_mul, map_add, f.commutes, hE] using hRec j
    have hReal : C * (q.fourDistance t (a j) * q.fourDistance t (b j)) =
        q.fourDistance t (a j) + q.fourDistance t (b j) := by
      have he' := congrArg g hEq
      simp only [map_mul, map_add, hScalar, he] at he'
      exact_mod_cast he'
    have hNe : q.fourDistance t (a j) ≠ q.fourDistance t (b j) := by
      intro h
      apply hDif j
      dsimp only [d]
      rw [map_sub, he, he, h, sub_self]
    apply (mul_lt_mul_right (mul_pos (q.fourDistance_pos ht (a j)) (q.fourDistance_pos ht (b j)))).mp
    dsimp only [p]
    rw [mul_right_comm C]
    calc
      _ < (q.fourDistance t (a j) + q.fourDistance t (b j)) ^ 2 := by
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)]
      _ = _ := by rw [hReal]; ring
  have hPS : p 0 + p 1 + p 2 = S := by
    have he' : h 0 + h 1 + h 2 = algebraMap ℂ A (S : ℂ) := by
      apply hf
      simpa only [map_add, hH, f.commutes] using hS
    have he'' := congrArg g he'
    simp only [map_add, hp, hScalar] at he''
    exact_mod_cast he''
  have hPQ : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = Q := by
    have he' : h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 = algebraMap ℂ A (Q : ℂ) := by
      apply hf
      simpa only [map_add, map_pow, hH, f.commutes] using hQ
    have he'' := congrArg g he'
    simp only [map_add, map_pow, hp, hScalar] at he''
    exact_mod_cast he''
  have hNondeg : S ^ 2 < 3 * Q := by
    rw [← hPS, ← hPQ]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hpNe),
      sq_nonneg (p 1 - p 2), sq_nonneg (p 2 - p 0)]
  have hGram : doubledGram (r 0 ^ 2) (r 1 ^ 2) (r 2 ^ 2) (s 2 ^ 2) (s 1 ^ 2) (s 0 ^ 2) = 0 := by
    have he := q.signedLength_gram
    dsimp only [r, s]
    change doubledGram ((c * q.signedLength 0) ^ 2) ((c * q.signedLength 1) ^ 2)
      ((c * q.signedLength 2) ^ 2) ((c * q.signedLength 3) ^ 2) ((c * q.signedLength 4) ^ 2)
      ((c * q.signedLength 5) ^ 2) = 0
    unfold doubledGram at he ⊢
    linear_combination c ^ 6 * he
  exact pair_sum_conic_gram_false (hpPos 0) (hpPos 1) (hpPos 2) hPS hPQ hNondeg
    (r 0) (r 1) (r 2) (s 0) (s 1) (s 2) (hProd 0) (hProd 1) (hProd 2) hS hQ hNC hGram

set_option synthInstance.maxHeartbeats 250000 in
/-- The pair-sum obstruction forces rigid rotation when the complementary
potentials have a common positive value and the scaled total length is constant. -/
theorem rigid_of_common_complementaryPotential
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (C S : ℝ) (hC : 0 < C)
    (hPartial : ∀ j, q.complementaryPotential j = algebraMap ℂ q.SignedDistanceField (C : ℂ))
    (hSum : algebraMap ℂ q.SignedDistanceField (C : ℂ) * ∑ e, q.signedLength e =
      algebraMap ℂ q.SignedDistanceField (S : ℂ)) : q.IsRigidRotation := by
  have hLengths := q.signedLengths_constant_of_common_complementaryPotential ht₀ hcenter hI C S hC hPartial hSum
  have hGround : (⊤ : IntermediateField ℂ q.SignedDistanceField) ≤ ⊥ := by
    rw [← q.signedLength_generates, IntermediateField.adjoin_le_iff]
    rintro _ ⟨e, rfl⟩
    exact IntermediateField.mem_bot.mpr (hLengths e)
  apply q.rigid_of_signedDistanceField_trdeg_zero ho hc hcenter ht₀
  apply trdeg_eq_zero_iff.mpr
  constructor
  intro x
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp (hGround (IntermediateField.mem_top (x := x)))
  exact isAlgebraic_algebraMap z

end

end SaariVerification.NewtonianTrajectory
