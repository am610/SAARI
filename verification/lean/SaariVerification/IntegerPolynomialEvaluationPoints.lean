import SaariVerification.PolynomialCoefficientBound
import Mathlib.Algebra.Polynomial.Div

namespace SaariVerification

open Polynomial

private noncomputable def rootFactorProduct (bases : List ℤ) : ℤ[X] := (bases.map (fun b => X - C b)).prod

private theorem rootFactorProduct_dvd (bases : List ℤ) (hDistinct : bases.Nodup) (p : ℤ[X])
    (hRoot : ∀ b ∈ bases, p.eval b = 0) : rootFactorProduct bases ∣ p := by
  induction bases generalizing p with
  | nil => simp [rootFactorProduct]
  | cons b bs ih =>
    have hb : X - C b ∣ p := dvd_iff_isRoot.mpr (hRoot b (by simp))
    obtain ⟨q, rfl⟩ := hb
    have hTail (c : ℤ) (hc : c ∈ bs) : q.eval c = 0 := by
      have h := hRoot c (by simp [hc])
      rw [eval_mul, eval_sub, eval_X, eval_C] at h
      have hne : c ≠ b := fun hcb => (List.nodup_cons.mp hDistinct).1 (hcb ▸ hc)
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    simpa only [rootFactorProduct, List.map_cons, List.prod_cons] using
      mul_dvd_mul_left (X - C b) (ih (List.nodup_cons.mp hDistinct).2 q hTail)

private theorem rootFactorProduct_eval_zero (bases : List ℤ) :
    (rootFactorProduct bases).eval 0 = (bases.map Neg.neg).prod := by
  induction bases with
  | nil => simp [rootFactorProduct]
  | cons b bs ih =>
    rw [show rootFactorProduct (b :: bs) = (X - C b) * rootFactorProduct bs by rfl]
    simp [eval_mul, eval_sub, ih]

private theorem intPolynomial_zero_of_bounded_eval_points (bases : List ℤ) (hDistinct : bases.Nodup)
    (hNonzero : ∀ b ∈ bases, b ≠ 0) (p : ℤ[X])
    (hBound : ∀ i, (p.coeff i).natAbs < (bases.map Neg.neg).prod.natAbs)
    (hEval : ∀ b ∈ bases, p.eval b = 0) : p = 0 := by
  have step (q : ℤ[X]) (h₀ : (q.coeff 0).natAbs < (bases.map Neg.neg).prod.natAbs)
      (he : ∀ b ∈ bases, q.eval b = 0) : q.coeff 0 = 0 ∧ ∀ b ∈ bases, q.divX.eval b = 0 := by
    obtain ⟨r, hq⟩ := rootFactorProduct_dvd bases hDistinct q he
    have hProduct : q.coeff 0 = (bases.map Neg.neg).prod * r.eval 0 := by
      rw [coeff_zero_eq_eval_zero, hq, eval_mul, rootFactorProduct_eval_zero]
    have hHead : q.coeff 0 = 0 := by
      by_contra hne
      have hr : r.eval 0 ≠ 0 := fun hz => hne (by rw [hProduct, hz, mul_zero])
      rw [hProduct, Int.natAbs_mul] at h₀
      exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hr))) h₀
    refine ⟨hHead, fun b hb => ?_⟩
    have h := congrArg (fun p : ℤ[X] => p.eval b) (X_mul_divX_add q)
    simp only [eval_add, eval_mul, eval_X, eval_C, hHead, add_zero, he b hb] at h
    exact (mul_eq_zero.mp h).resolve_left (hNonzero b hb)
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | zero => exact (step p (hBound 0) hEval).1
  | succ i ih =>
    rw [← coeff_divX]
    exact ih p.divX (fun j => by rw [coeff_divX]; exact hBound (j + 1)) (step p (hBound 0) hEval).2

/-- Several smaller exact evaluations can replace one large evaluation
base. The absolute product of the distinct nonzero bases must exceed
the sum of the two polynomials' absolute coefficient bounds. -/
theorem intPolynomial_eq_of_absSum_eval_points (bases : List ℤ) (hDistinct : bases.Nodup)
    (hNonzero : ∀ b ∈ bases, b ≠ 0) (p q : ℤ[X])
    (hBound : coefficientAbsSum p + coefficientAbsSum q < (bases.map Neg.neg).prod.natAbs)
    (hEval : ∀ b ∈ bases, p.eval b = q.eval b) : p = q := by
  apply sub_eq_zero.mp (intPolynomial_zero_of_bounded_eval_points bases hDistinct hNonzero (p - q) ?_ ?_)
  · intro i
    rw [coeff_sub]
    exact ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      (coeff_natAbs_le_coefficientAbsSum p i) (coeff_natAbs_le_coefficientAbsSum q i))).trans_lt hBound
  · intro b hb
    rw [eval_sub, hEval b hb, sub_self]

end SaariVerification
