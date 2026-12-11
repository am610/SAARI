import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace SaariVerification

open Polynomial

/-- Agreement at more distinct samples than the degree bound determines
the polynomial over a field. -/
theorem polynomial_eq_of_sample_values {K : Type*} [Field K] (p q : K[X])
    (s : Finset K) (n : ℕ) (hCard : n < s.card) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : ∀ x ∈ s, p.eval x = q.eval x) : p = q := by
  by_contra h
  have hDiff : p - q ≠ 0 := sub_ne_zero.mpr h
  have hSub : s.val ⊆ (p - q).roots := by
    intro x hx
    change x ∈ s at hx
    rw [Polynomial.mem_roots hDiff, Polynomial.IsRoot, eval_sub, he x hx, sub_self]
  have hBound : (p - q).natDegree ≤ n := (natDegree_sub_le p q).trans (max_le hp hq)
  exact (not_le_of_gt hCard) ((card_le_degree_of_subset_roots hSub).trans hBound)

/-- Agreement on a rectangular sample grid determines a bivariate
polynomial with the supplied bounds on both variable degrees. -/
theorem bivariate_eq_of_sample_values {K : Type*} [Field K] (p q : K[X][X])
    (hValues lValues : Finset K) (m n : ℕ)
    (hH : n < hValues.card) (hL : m < lValues.card)
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    (hpH : ∀ i, (p.coeff i).natDegree ≤ n) (hqH : ∀ i, (q.coeff i).natDegree ≤ n)
    (he : ∀ h ∈ hValues, ∀ l ∈ lValues, p.eval₂ (evalRingHom h) l = q.eval₂ (evalRingHom h) l) :
    p = q := by
  apply Polynomial.ext
  intro i
  apply polynomial_eq_of_sample_values (p.coeff i) (q.coeff i) hValues n hH (hpH i) (hqH i)
  intro h hh
  let f := evalRingHom h
  have hPoly : p.map f = q.map f := by
    apply polynomial_eq_of_sample_values _ _ lValues m hL
      (natDegree_map_le.trans hp) (natDegree_map_le.trans hq)
    intro l hl
    rw [eval_map, eval_map]
    exact he h hh l hl
  have hCoeff := congrArg (fun v : K[X] => v.coeff i) hPoly
  change (p.map f).coeff i = (q.map f).coeff i at hCoeff
  rwa [coeff_map, coeff_map] at hCoeff

end SaariVerification
