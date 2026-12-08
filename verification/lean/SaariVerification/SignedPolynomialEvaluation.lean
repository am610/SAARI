import SaariVerification.DenseModularCertificate

namespace SaariVerification

open Polynomial

/-- Horner evaluation of an ascending coefficient list, including
signed coefficients. -/
def evaluateCoefficients {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (z : S) : List R → S
  | [] => 0
  | a :: as => f a + z * evaluateCoefficients f z as

theorem eval₂_polynomialOfCoefficients {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (z : S)
    (cs : List R) : (polynomialOfCoefficients cs).eval₂ f z = evaluateCoefficients f z cs := by
  induction cs with
  | nil => simp [polynomialOfCoefficients, evaluateCoefficients]
  | cons a as ih => simp [polynomialOfCoefficients, evaluateCoefficients, ih, eval₂_mul]

private theorem intPolynomial_zero_of_bounded_eval {B : ℤ} (hB : B ≠ 0) (p : ℤ[X])
    (hBound : ∀ i, (p.coeff i).natAbs < B.natAbs) (he : p.eval B = 0) : p = 0 := by
  have step (q : ℤ[X]) (h₀ : (q.coeff 0).natAbs < B.natAbs) (he : q.eval B = 0) :
      q.coeff 0 = 0 ∧ q.divX.eval B = 0 := by
    have hEval : B * q.divX.eval B + q.coeff 0 = 0 := by
      have h := congrArg (fun p : ℤ[X] => p.eval B) (X_mul_divX_add q)
      simpa only [eval_add, eval_mul, eval_X, eval_C, he] using h
    have hHead : q.coeff 0 = 0 := by
      by_contra hn
      have hProduct : q.coeff 0 = B * (-q.divX.eval B) := by
        rw [mul_neg]
        linear_combination hEval
      have hTail : -q.divX.eval B ≠ 0 := by
        intro h
        rw [hProduct, h, mul_zero] at hn
        exact hn rfl
      have hPos := Int.natAbs_pos.mpr hTail
      rw [hProduct, Int.natAbs_mul] at h₀
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ hPos)) h₀
    rw [hHead, add_zero] at hEval
    exact ⟨hHead, (mul_eq_zero.mp hEval).resolve_left hB⟩
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | zero => exact (step p (hBound 0) he).1
  | succ i ih =>
    rw [← coeff_divX]
    exact ih p.divX (fun j => by rw [coeff_divX]; exact hBound (j + 1)) (step p (hBound 0) he).2

/-- Equality at a single integer base checks equality of polynomials
with signed coefficients once the coefficient differences fit below
the base. -/
theorem intPolynomial_eq_of_bounded_eval {B : ℤ} (hB : B ≠ 0) (p q : ℤ[X])
    (hBound : ∀ i, (p.coeff i - q.coeff i).natAbs < B.natAbs) (he : p.eval B = q.eval B) : p = q := by
  apply sub_eq_zero.mp (intPolynomial_zero_of_bounded_eval hB (p - q) (fun i => by simpa only [coeff_sub] using hBound i) ?_)
  rw [eval_sub, he, sub_self]

end SaariVerification
