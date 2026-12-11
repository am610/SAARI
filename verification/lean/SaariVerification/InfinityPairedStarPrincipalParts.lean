import SaariVerification.InfinityPairedStarCoefficients

namespace SaariVerification

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 2600000 in
/-- Pole terms with the same normalized squared principal parts share
their normalized principal parts. A zero sum of leading coefficients
then makes the sum of the signed lengths regular. -/
theorem paired_star_length_sum_regular_of_squared_comparisons {K : Type*} [Field K] [CharZero K]
    (p : ℤ) (R : Fin 3 → K⸨X⸩) (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0)
    (hLead : ∀ i, LaurentTermAt (R i) p (a i))
    (hSum : ∑ i, a i = 0) :
    let T (i : Fin 3) := (HahnSeries.C (a i))⁻¹ * R i
    (∀ i, LaurentTermAt (T i ^ 2 - T 0 ^ 2) p ((T i ^ 2 - T 0 ^ 2).coeff p)) →
    LaurentTermAt (∑ i, R i) 0 ((∑ i, R i).coeff 0) := by
  intro T hSq
  have hConst (v : K) : LaurentTermAt (HahnSeries.C v : K⸨X⸩) 0 v :=
    LaurentTermAt.const v
  have hT (i : Fin 3) : LaurentTermAt (T i) p 1 := by
    have h := ((hConst (a i)).inv (ha i)).mul (hLead i)
    simpa only [neg_zero, zero_add, inv_mul_cancel₀ (ha i)] using h
  have hDiff (i : Fin 3) :
      LaurentTermAt (T i - T 0) 0 ((T i - T 0).coeff 0) := by
    have hA : LaurentTermAt (T i + T 0) p 2 := by
      simpa only [one_add_one_eq_two] using (hT i).add (hT 0)
    have hNZ : T i + T 0 ≠ 0 := hA.ne_zero (by norm_num)
    have hQ : (T i ^ 2 - T 0 ^ 2) * (T i + T 0)⁻¹ = T i - T 0 := by
      rw [show T i ^ 2 - T 0 ^ 2 = (T i - T 0) * (T i + T 0) by ring,
        mul_assoc, mul_inv_cancel₀ hNZ, mul_one]
    have h := (hSq i).mul (hA.inv (by norm_num))
    rw [hQ, add_neg_cancel] at h
    exact ⟨h.lower, rfl⟩
  have hSum' : (∑ i, HahnSeries.C (a i) * (T i - T 0)) = ∑ i, R i := by
    have hC (i : Fin 3) : HahnSeries.C (a i) * T i = R i := by
      change HahnSeries.C (a i) * ((HahnSeries.C (a i))⁻¹ * R i) = _
      rw [← mul_assoc, mul_inv_cancel₀ ((hConst (a i)).ne_zero (ha i)), one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hC,
      ← map_sum, hSum, map_zero, zero_mul, sub_zero]
  have h := LaurentTermAt.finset_sum Finset.univ (fun i _ => (hConst (a i)).mul (hDiff i))
  rw [hSum', add_zero] at h
  exact ⟨h.lower, rfl⟩

set_option maxHeartbeats 5500000 in
/-- If the inner acceleration has a common multiplier through the
polar orders, the signed outer lengths have a regular sum. -/
theorem paired_star_length_sum_regular_of_euler_modes
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (c X₀ : K⸨X⸩) (c₀ : K) (hc : LaurentTermAt c 0 c₀) (hc₀ : c₀ ≠ 0)
    (p : ℤ) (hp : p < 0) (b : K) (hb : b ≠ 0)
    (X Y R : Fin 3 → K⸨X⸩) (x a : Fin 3 → K) (ha : ∀ i, a i ≠ 0)
    (hX₀ : LaurentTermAt X₀ 0 (X₀.coeff 0))
    (hX : ∀ i, LaurentTermAt (X i) (2 * p) (x i))
    (hY : ∀ i, LaurentTermAt (Y i) 0 b)
    (hYtail : ∀ i, LaurentTermAt (Y i - HahnSeries.C b) (-(2 * p))
      ((Y i - HahnSeries.C b).coeff (-(2 * p))))
    (hR : ∀ i, LaurentTermAt (R i) p (a i))
    (hSq : ∀ i, R i ^ 2 = (X i - X₀) * Y i)
    (hSum : ∑ i, a i = 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let m := (((2 * p : ℤ) : K) * c₀) ^ 2
    let E (i : Fin 3) := D (D (X i)) - HahnSeries.C m * X i
    (∀ i, LaurentTermAt (E i) p ((E i).coeff p)) →
    LaurentTermAt (∑ i, R i) 0 ((∑ i, R i).coeff 0) := by
  intro D m E hE
  letI : Module k K⸨X⸩ := Algebra.toModule
  let T (i : Fin 3) := (HahnSeries.C (a i))⁻¹ * R i
  let C := (HahnSeries.C (Γ := ℤ) (R := K))
  let Q (i : Fin 3) := C ((a i ^ 2)⁻¹) * X i
  have hConst (u : K) : LaurentTermAt (C u) 0 u := LaurentTermAt.const u
  have hXlead (i : Fin 3) : a i ^ 2 = x i * b := by
    have h := ((hX i).sub (hX₀.earlier (show 2 * p < 0 by omega))).mul (hY i)
    rw [add_zero, ← hSq i] at h
    simpa only [sub_zero] using (hR i).sq.coeff.symm.trans h.coeff
  have hQ (i : Fin 3) : LaurentTermAt (Q i) (2 * p) b⁻¹ := by
    have h := (hConst ((a i ^ 2)⁻¹)).mul (hX i)
    have he : (a i ^ 2)⁻¹ * x i = b⁻¹ := by
      have hx : x i ≠ 0 := fun hz => pow_ne_zero 2 (ha i) (by rw [hXlead, hz, zero_mul])
      rw [hXlead, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    rw [zero_add, he] at h
    exact h
  have hDC (u : K) : D (C u) = 0 := LaurentTermAt.derivative_const c u
  have hDmul (u : K) (z : K⸨X⸩) : D (C u * z) = C u * D z := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDC, mul_zero, add_zero]
  have hED (i : Fin 3) :
      D (D (Q i - Q 0)) - C m * (Q i - Q 0) =
        C ((a i ^ 2)⁻¹) * E i - C ((a 0 ^ 2)⁻¹) * E 0 := by
    simp only [Q, E, map_sub, hDmul]
    ring
  have hComparison (i : Fin 3) :
      LaurentTermAt (Q i - Q 0) p ((Q i - Q 0).coeff p) := by
    have h := (hQ i).sub (hQ 0)
    rw [sub_self] at h
    apply euler_mode_subleading_bound (k := k) c (Q i - Q 0) c₀ (2 * p) p hp.le hc₀ hc h
    change LaurentTermAt (D (D (Q i - Q 0)) - C m * (Q i - Q 0)) p _
    rw [hED]
    have ht := ((hConst ((a i ^ 2)⁻¹)).mul (hE i)).sub
      ((hConst ((a 0 ^ 2)⁻¹)).mul (hE 0))
    rw [zero_add] at ht
    exact ⟨ht.lower, rfl⟩
  have hError (i : Fin 3) :
      LaurentTermAt (T i ^ 2 - C b * Q i) 0 ((T i ^ 2 - C b * Q i).coeff 0) := by
    have he : T i ^ 2 - C b * Q i =
        C ((a i ^ 2)⁻¹) * (X i * (Y i - C b) - X₀ * Y i) := by
      dsimp only [T, Q, C]
      rw [mul_pow, ← map_inv₀, ← map_pow, ← inv_pow, hSq]
      ring
    rw [he]
    have ht := (hX i).mul (hYtail i)
    rw [add_neg_cancel] at ht
    have hu := (hX₀.mul (hY i))
    rw [add_zero] at hu
    have hv := (hConst ((a i ^ 2)⁻¹)).mul (ht.sub hu)
    rw [add_zero] at hv
    exact ⟨hv.lower, rfl⟩
  apply paired_star_length_sum_regular_of_squared_comparisons p R a ha hR hSum
  intro i
  change LaurentTermAt (T i ^ 2 - T 0 ^ 2) p _
  have he : T i ^ 2 - T 0 ^ 2 =
      C b * (Q i - Q 0) + ((T i ^ 2 - C b * Q i) - (T 0 ^ 2 - C b * Q 0)) := by ring
  rw [he]
  have h := (hConst b).mul (hComparison i)
  rw [zero_add] at h
  have h' := h.add (((hError i).sub (hError 0)).earlier hp)
  exact ⟨h'.lower, rfl⟩

end SaariVerification
