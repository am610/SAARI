import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- The sum of the absolute values of an integer polynomial's coefficients. -/
noncomputable def coefficientAbsSum (p : ℤ[X]) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs

private theorem coefficientAbsSum_eq_sum (p : ℤ[X]) (s : Finset ℕ) (hs : p.support ⊆ s) :
    coefficientAbsSum p = ∑ i ∈ s, (p.coeff i).natAbs := by
  apply Finset.sum_subset hs
  intro i _ hi
  rw [Polynomial.not_mem_support_iff.mp hi, Int.natAbs_zero]

theorem coeff_natAbs_le_coefficientAbsSum (p : ℤ[X]) (i : ℕ) : (p.coeff i).natAbs ≤ coefficientAbsSum p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun j => (p.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.not_mem_support_iff.mp hi]

@[simp] theorem coefficientAbsSum_zero : coefficientAbsSum (0 : ℤ[X]) = 0 := by simp [coefficientAbsSum]

@[simp] theorem coefficientAbsSum_neg (p : ℤ[X]) : coefficientAbsSum (-p) = coefficientAbsSum p := by
  simp [coefficientAbsSum]

theorem coefficientAbsSum_add_le (p q : ℤ[X]) :
    coefficientAbsSum (p + q) ≤ coefficientAbsSum p + coefficientAbsSum q := by
  classical
  let s := p.support ∪ q.support
  rw [coefficientAbsSum_eq_sum (p + q) s support_add,
    coefficientAbsSum_eq_sum p s Finset.subset_union_left, coefficientAbsSum_eq_sum q s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

theorem coefficientAbsSum_sub_le (p q : ℤ[X]) :
    coefficientAbsSum (p - q) ≤ coefficientAbsSum p + coefficientAbsSum q := by
  simpa only [sub_eq_add_neg, coefficientAbsSum_neg] using coefficientAbsSum_add_le p (-q)

theorem coefficientAbsSum_sum_le {α : Type*} (s : Finset α) (p : α → ℤ[X]) :
    coefficientAbsSum (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coefficientAbsSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (coefficientAbsSum_add_le _ _).trans (Nat.add_le_add_left ih _)

@[simp] theorem coefficientAbsSum_monomial (n : ℕ) (a : ℤ) : coefficientAbsSum (monomial n a) = a.natAbs := by
  by_cases h : a = 0
  · simp [h]
  · simp [coefficientAbsSum, support_monomial, h]

theorem coefficientAbsSum_mul_le (p q : ℤ[X]) :
    coefficientAbsSum (p * q) ≤ coefficientAbsSum p * coefficientAbsSum q := by
  let f (i : ℕ) := monomial i (p.coeff i)
  let g (i : ℕ) := monomial i (q.coeff i)
  have hf : ∑ i ∈ p.support, f i = p := p.sum_monomial_eq
  have hg : ∑ i ∈ q.support, g i = q := q.sum_monomial_eq
  calc
    coefficientAbsSum (p * q) = coefficientAbsSum (∑ i ∈ p.support, ∑ j ∈ q.support, f i * g j) := by
      apply congrArg coefficientAbsSum
      calc
        p * q = (∑ i ∈ p.support, f i) * (∑ j ∈ q.support, g j) := congrArg₂ (· * ·) hf.symm hg.symm
        _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coefficientAbsSum (f i * g j) :=
      (coefficientAbsSum_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => coefficientAbsSum_sum_le _ _)
    _ = _ := by
      simp only [f, g, monomial_mul_monomial, coefficientAbsSum_monomial, Int.natAbs_mul]
      unfold coefficientAbsSum
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

@[simp] theorem coefficientAbsSum_C (a : ℤ) : coefficientAbsSum (C a) = a.natAbs := by
  rw [← monomial_zero_left, coefficientAbsSum_monomial]

@[simp] theorem coefficientAbsSum_X : coefficientAbsSum (X : ℤ[X]) = 1 := by
  rw [show (X : ℤ[X]) = monomial 1 1 by simp [← C_mul_X_pow_eq_monomial], coefficientAbsSum_monomial]
  rfl

theorem coefficientAbsSum_polynomialOfCoefficients_le (cs : List ℤ) :
    coefficientAbsSum (polynomialOfCoefficients cs) ≤ (cs.map Int.natAbs).sum := by
  induction cs with
  | nil => simp [polynomialOfCoefficients]
  | cons c cs ih =>
    unfold polynomialOfCoefficients
    refine (coefficientAbsSum_add_le _ _).trans ?_
    simp only [coefficientAbsSum_C, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ((coefficientAbsSum_mul_le _ _).trans (by simpa using ih)) _

/-- A base beyond the sum of the two absolute coefficient bounds
certifies equality of two signed integer polynomials by evaluation. -/
theorem intPolynomial_eq_of_absSum_eval {B : ℤ} (hB : B ≠ 0) (p q : ℤ[X])
    (hBound : coefficientAbsSum p + coefficientAbsSum q < B.natAbs) (he : p.eval B = q.eval B) : p = q := by
  apply intPolynomial_eq_of_bounded_eval hB p q _ he
  intro i
  exact ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    (coeff_natAbs_le_coefficientAbsSum p i) (coeff_natAbs_le_coefficientAbsSum q i))).trans_lt hBound

end SaariVerification
