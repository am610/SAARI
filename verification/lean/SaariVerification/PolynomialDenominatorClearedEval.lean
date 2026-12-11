import Mathlib.Algebra.Polynomial.Eval.Degree

namespace SaariVerification

open Polynomial
open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate at a ratio with the denominator cleared to the given degree. -/
noncomputable def denominatorClearedEval (p : R[X]) (n : ℕ) (a b : R) : R :=
  ∑ k ∈ Finset.range (n + 1), p.coeff k * a ^ (n - k) * b ^ k

theorem denominatorClearedEval_map (f : R →+* S) (p : R[X]) (n : ℕ) (a b : R) :
    f (denominatorClearedEval p n a b) = denominatorClearedEval (p.map f) n (f a) (f b) := by
  simp only [denominatorClearedEval, map_sum, map_mul, map_pow, coeff_map]

/-- A cross-multiplied ratio identity suffices to specialize the
denominator-cleared polynomial. -/
theorem denominatorClearedEval_eq_mul_eval₂ (f : R →+* S) (p : R[X]) (n : ℕ)
    (hp : p.natDegree ≤ n) (a b : R) (z : S) (hz : f a * z = f b) :
    f (denominatorClearedEval p n a b) = f a ^ n * p.eval₂ f z := by
  rw [denominatorClearedEval, map_sum, eval₂_eq_sum_range' f (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, ← hz, mul_pow]
  calc
    _ = f a ^ (n - k + k) * (f (p.coeff k) * z ^ k) := by rw [pow_add]; ac_rfl
    _ = _ := by rw [Nat.sub_add_cancel hkn]

end SaariVerification
