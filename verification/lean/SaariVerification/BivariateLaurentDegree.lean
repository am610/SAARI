import SaariVerification.RingDegreeFiltration
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Support

namespace SaariVerification

open Polynomial
open scoped BigOperators LaurentPolynomial Pointwise

/-- Grade a Laurent polynomial in scale and a polynomial in angle using
an arbitrary integer weight for each variable. -/
def bivariateLaurentBound {R : Type*} [CommRing R] (a b : ℤ)
    (p : R[T;T⁻¹][X]) (d : ℤ) : Prop :=
  ∀ i : ℕ, ∀ j : ℤ, (p.coeff i) j ≠ 0 → a * (i : ℤ) + b * j ≤ d

noncomputable def bivariateLaurentFiltration (R : Type*) [CommRing R] (a b : ℤ) :
    RingDegreeFiltration R[T;T⁻¹][X] where
  bounded := bivariateLaurentBound a b
  mono h hp i j hn := (hp i j hn).trans h
  zero d i j h := (h (by simp)).elim
  one := by
    intro i j h
    have hi : i = 0 := by by_contra hn; simp [coeff_one, hn] at h
    subst i
    have hj : j = 0 := by
      have hm : j ∈ (1 : R[T;T⁻¹]).support := by
        simpa only [coeff_one_zero, Finsupp.mem_support_iff] using h
      simpa using AddMonoidAlgebra.support_one_subset hm
    subst j
    simp
  add := by
    intro p q d hp hq i j h
    rw [coeff_add, Finsupp.add_apply] at h
    by_cases hz : (p.coeff i) j = 0
    · rw [hz, zero_add] at h
      exact hq i j h
    · exact hp i j hz
  neg := by
    intro p d hp i j h
    rw [coeff_neg, Finsupp.neg_apply, neg_ne_zero] at h
    exact hp i j h
  mul := by
    classical
    intro p q d e hp hq i j h
    rw [coeff_mul] at h
    have hsum : (∑ k ∈ Finset.antidiagonal i, ((p.coeff k.1) * (q.coeff k.2)) j) ≠ 0 := by
      change Finsupp.applyAddHom j (∑ k ∈ Finset.antidiagonal i, p.coeff k.1 * q.coeff k.2) ≠ 0 at h
      rw [map_sum] at h
      exact h
    obtain ⟨k, hk, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hJ : j ∈ (p.coeff k.1 * q.coeff k.2).support := Finsupp.mem_support_iff.mpr hprod
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_image₂.mp (AddMonoidAlgebra.support_mul _ _ hJ)
    have hU := hp k.1 u (Finsupp.mem_support_iff.mp hu)
    have hV := hq k.2 v (Finsupp.mem_support_iff.mp hv)
    have hi := Finset.mem_antidiagonal.mp hk
    rw [← hi, ← huv, Nat.cast_add, mul_add, mul_add]
    omega

theorem bivariateLaurent_monomial_bound {R : Type*} [CommRing R] (a b : ℤ) (i : ℕ) (j : ℤ) (r : R) :
    (bivariateLaurentFiltration R a b).bounded (monomial i (LaurentPolynomial.C r * LaurentPolynomial.T j))
      (a * (i : ℤ) + b * j) := by
  intro m n h
  rw [coeff_monomial] at h
  split_ifs at h with hi
  · subst m
    rw [← LaurentPolynomial.single_eq_C_mul_T] at h
    have hn : j = n := by
      by_contra hn
      exact h (Finsupp.single_eq_of_ne hn)
    rw [hn]
  · exact (h (by simp)).elim

theorem bivariateLaurent_constant_bound {R : Type*} [CommRing R] (a b : ℤ) (r : R) :
    (bivariateLaurentFiltration R a b).bounded (C (LaurentPolynomial.C r)) 0 := by
  simpa only [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, LaurentPolynomial.T_zero, Nat.cast_zero,
    mul_zero, zero_add] using bivariateLaurent_monomial_bound a b 0 0 r

end SaariVerification
