import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

/-!
An integrally closed local domain contains both roots of a quadratic
whose sum and product are already in the local domain.
-/
namespace SaariVerification

open Polynomial

/-- The sum and product determine a monic quadratic over the local ring. -/
theorem integrally_closed_quadratic_roots_regular {A F : Type*}
    [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F] [IsIntegrallyClosed A]
    (u v : F) (S P : A) (hSum : u + v = algebraMap A F S) (hProduct : u * v = algebraMap A F P) :
    (∃ X : A, algebraMap A F X = u) ∧ (∃ Y : A, algebraMap A F Y = v) := by
  let q : A[X] := X ^ 2 + (C (-S) * X + C P)
  have hDeg' : (C (-S) * X : A[X]).degree ≤ 1 := by
    apply (degree_mul_le _ _).trans
    rw [degree_X]
    simpa only [zero_add] using add_le_add_right (degree_C_le (a := -S)) (1 : WithBot ℕ)
  have hDeg : (C (-S) * X + C P : A[X]).degree < 2 := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply lt_of_le_of_lt (max_le hDeg' (degree_C_le.trans (by norm_num)))
    norm_num
  have hMonic : q.Monic := monic_X_pow_add hDeg
  constructor
  · apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨q, hMonic, ?_⟩
    change q.eval₂ (algebraMap A F) u = 0
    simp only [q, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_neg, map_neg]
    linear_combination u * hSum - hProduct
  · apply IsIntegrallyClosed.algebraMap_eq_of_integral
    refine ⟨q, hMonic, ?_⟩
    change q.eval₂ (algebraMap A F) v = 0
    simp only [q, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_neg, map_neg]
    linear_combination v * hSum - hProduct

end SaariVerification
