import SaariVerification.BivariateLaurentClearing

namespace SaariVerification

open Polynomial
open scoped LaurentPolynomial

private noncomputable def laurentVariableUnit (R : Type*) [CommRing R] : R[T;T⁻¹]ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

/-- Change Laurent coefficients while preserving the scale variable. -/
noncomputable def laurentCoefficientMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    R[T;T⁻¹] →+* S[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) (laurentVariableUnit S)

@[simp] theorem laurentCoefficientMap_C {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    laurentCoefficientMap f (LaurentPolynomial.C r) = LaurentPolynomial.C (f r) :=
  LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem laurentCoefficientMap_T {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℤ) :
    laurentCoefficientMap f (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  unfold laurentCoefficientMap
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [LaurentPolynomial.eval₂_T_n]
    change (LaurentPolynomial.T (1 : ℤ) : S[T;T⁻¹]) ^ n = _
    rw [LaurentPolynomial.T_pow, mul_one]
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (lt_of_not_ge hn))
    rw [LaurentPolynomial.eval₂_T_neg_n]
    change (LaurentPolynomial.T (-1 : ℤ) : S[T;T⁻¹]) ^ k = _
    rw [LaurentPolynomial.T_pow, mul_neg, mul_one]

theorem laurentCoefficientMap_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : R[T;T⁻¹]) (i : ℤ) : (laurentCoefficientMap f p) i = f (p i) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (laurentCoefficientMap f p) i + (laurentCoefficientMap f q) i = f (p i + q i)
    rw [hp, hq, map_add]
  | C_mul_T n r =>
    rw [map_mul, laurentCoefficientMap_C, laurentCoefficientMap_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

private theorem trunc_coeff {R : Type*} [CommRing R] (p : R[T;T⁻¹]) (i : ℕ) :
    (LaurentPolynomial.trunc p).coeff i = p (i : ℤ) := by
  rw [LaurentPolynomial.trunc, AddMonoidHom.comp_apply]
  change (Polynomial.toFinsuppIso R ((Polynomial.toFinsuppIso R).symm
    (Finsupp.comapDomain.addMonoidHom Int.ofNat_injective p))) i = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem laurentCoefficientMap_trunc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : R[T;T⁻¹]) :
    LaurentPolynomial.trunc (laurentCoefficientMap f p) = (LaurentPolynomial.trunc p).map f := by
  apply Polynomial.ext
  intro n
  rw [coeff_map, trunc_coeff, trunc_coeff, laurentCoefficientMap_apply]

/-- Clearing and changing the base coefficient ring commute. -/
theorem map_clearLaurentPower {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n m : ℕ) (p : R[T;T⁻¹][X]) :
    (clearLaurentPower n m p).map (Polynomial.mapRingHom f) =
      clearLaurentPower n m (p.map (laurentCoefficientMap f)) := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, clearLaurentPower_coeff, clearLaurentPower_coeff, coeff_map]
  split_ifs
  · change (LaurentPolynomial.trunc (p.coeff i * LaurentPolynomial.T n)).map f =
      LaurentPolynomial.trunc (laurentCoefficientMap f (p.coeff i) * LaurentPolynomial.T n)
    rw [← laurentCoefficientMap_trunc, map_mul, laurentCoefficientMap_T]
  · exact map_zero (Polynomial.mapRingHom f)

end SaariVerification
