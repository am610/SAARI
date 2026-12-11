import SaariVerification.BivariateLaurentDegree

namespace SaariVerification

open Polynomial
open scoped BigOperators LaurentPolynomial

private theorem laurentTrunc_coeff {R : Type*} [CommRing R] (p : R[T;T⁻¹]) (i : ℕ) :
    (LaurentPolynomial.trunc p).coeff i = p (i : ℤ) := by
  rw [LaurentPolynomial.trunc, AddMonoidHom.comp_apply]
  change (Polynomial.toFinsuppIso R ((Polynomial.toFinsuppIso R).symm
    (Finsupp.comapDomain.addMonoidHom Int.ofNat_injective p))) i = _
  rw [RingEquiv.apply_symm_apply]
  rfl

private theorem toLaurent_trunc_of_nonnegative {R : Type*} [CommRing R] (p : R[T;T⁻¹])
    (hp : ∀ i : ℤ, i < 0 → p i = 0) :
    Polynomial.toLaurent (LaurentPolynomial.trunc p) = p := by
  ext i
  rw [Polynomial.toLaurent_apply]
  change (Finsupp.mapDomain Int.ofNat (LaurentPolynomial.trunc p).toFinsupp) i = p i
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi
    exact (Finsupp.mapDomain_apply Int.ofNat_injective (LaurentPolynomial.trunc p).toFinsupp i).trans
      (laurentTrunc_coeff p i)
  · rw [Finsupp.mapDomain_notin_range]
    · exact (hp i (lt_of_not_ge hi)).symm
    · intro he
      obtain ⟨j, rfl⟩ := he
      exact hi (Int.ofNat_nonneg j)

private theorem shiftLaurent_apply {R : Type*} [CommRing R] (p : R[T;T⁻¹]) (n i : ℤ) :
    (p * LaurentPolynomial.T n : R[T;T⁻¹]) i = p (i - n) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.mul_single_apply, mul_one]

/-- Clear a scale monomial from an angular polynomial with Laurent
coefficients, retaining the nominal angular degree bound `m`. -/
noncomputable def clearLaurentPower {R : Type*} [CommRing R] (n m : ℕ)
    (p : R[T;T⁻¹][X]) : R[X][X] :=
  ∑ i ∈ Finset.range (m + 1), monomial i (LaurentPolynomial.trunc (p.coeff i * LaurentPolynomial.T n))

theorem clearLaurentPower_coeff {R : Type*} [CommRing R] (n m i : ℕ) (p : R[T;T⁻¹][X]) :
    (clearLaurentPower n m p).coeff i =
      if i ≤ m then LaurentPolynomial.trunc (p.coeff i * LaurentPolynomial.T n) else 0 := by
  classical
  rw [clearLaurentPower, finset_sum_coeff]
  by_cases hi : i ≤ m
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      rw [coeff_monomial, if_neg hj]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_monomial, if_neg (by have h := Finset.mem_range.mp hj; omega)]

theorem clearLaurentPower_natDegree_le {R : Type*} [CommRing R] (n m : ℕ) (p : R[T;T⁻¹][X]) :
    (clearLaurentPower n m p).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [clearLaurentPower_coeff, if_neg (not_le_of_gt hi)]

/-- A valid clearing multiplies the Laurent polynomial by the scale monomial. -/
theorem clearLaurentPower_map_toLaurent {R : Type*} [CommRing R] (n m : ℕ)
    (p : R[T;T⁻¹][X]) (hAng : bivariateLaurentBound 1 0 p m)
    (hMin : bivariateLaurentBound 0 (-1) p n) :
    (clearLaurentPower n m p).map Polynomial.toLaurent = C (LaurentPolynomial.T n) * p := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, clearLaurentPower_coeff, coeff_C_mul, mul_comm (LaurentPolynomial.T (n : ℤ)) (p.coeff i)]
  by_cases hi : i ≤ m
  · rw [if_pos hi]
    apply toLaurent_trunc_of_nonnegative
    intro j hj
    rw [shiftLaurent_apply]
    by_contra hn
    have h := hMin i (j - (n : ℤ)) hn
    simp only [zero_mul, zero_add, neg_mul, one_mul] at h
    omega
  · rw [if_neg hi, map_zero]
    have hz : p.coeff i = 0 := by
      ext j
      change (p.coeff i) j = 0
      by_contra hn
      have h := hAng i j hn
      simp only [one_mul, zero_mul, add_zero] at h
      omega
    rw [hz, zero_mul]

/-- The cleared coefficients have total degree bounded by the original
weighted Laurent degree plus the clearing power. -/
theorem clearLaurentPower_totalDegree_le {R : Type*} [CommRing R] (n m : ℕ)
    (p : R[T;T⁻¹][X]) (hMax : bivariateLaurentBound 1 1 p 0) :
    ∀ i, (clearLaurentPower n m p).coeff i ≠ 0 →
      ((clearLaurentPower n m p).coeff i).natDegree + i ≤ n := by
  intro i hi
  rw [clearLaurentPower_coeff] at hi ⊢
  split_ifs at hi ⊢ with hm
  · let q := LaurentPolynomial.trunc (p.coeff i * LaurentPolynomial.T n)
    have hq : q ≠ 0 := hi
    have h := leadingCoeff_ne_zero.mpr hq
    change (LaurentPolynomial.trunc (p.coeff i * LaurentPolynomial.T n)).coeff q.natDegree ≠ 0 at h
    rw [laurentTrunc_coeff, shiftLaurent_apply] at h
    have he := hMax i ((q.natDegree : ℤ) - (n : ℤ)) h
    change q.natDegree + i ≤ n
    simp only [one_mul] at he
    omega
  · exact (hi rfl).elim

end SaariVerification
