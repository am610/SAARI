import SaariVerification.PackedPolynomialIdentity
import Mathlib.Data.List.GetD

namespace SaariVerification.BivariateIdentityExpr

open Polynomial
open scoped BigOperators

/-- Store each outer coefficient as a list of blocks of inner coefficients. -/
abbrev CoefficientRows := List (List (List ℤ))

/-- Embed one row as a constant polynomial in the outer variable. -/
def constantRow (rows : CoefficientRows) (j : ℕ) : BivariateIdentityExpr :=
  .blocks [rows.getD j []]

theorem reduce_constantRow (p : ℕ) (rows : CoefficientRows) (j : ℕ) :
    (constantRow rows j).reduce p = C (((.blocks rows : BivariateIdentityExpr).reduce p).coeff j) := by
  rw [constantRow, reduce_blocks, reduce_blocks, List.map_singleton, reduce_rows_singleton, reduce_rows_coeff]
  rw [show ([] : List ℤ) = ([] : List (List ℤ)).flatten from rfl, List.getD_map]

private def sumRows (term : ℕ → BivariateIdentityExpr) : ℕ → BivariateIdentityExpr
  | 0 => .rows []
  | n + 1 => .add (sumRows term n) (term n)

private theorem reduce_sumRows (p : ℕ) (term : ℕ → BivariateIdentityExpr) (n : ℕ) :
    (sumRows term n).reduce p = ∑ j ∈ Finset.range n, (term j).reduce p := by
  induction n with
  | zero => simp [sumRows, reduce, polynomial, bivariateOfCoefficientRows, polynomialOfCoefficients]
  | succ n ih => rw [sumRows, reduce_add, ih, Finset.sum_range_succ]

/-- Isolate a coefficient of a product so it can be checked with one
univariate packed integer identity. -/
def convolutionRow (a b : CoefficientRows) (j : ℕ) : BivariateIdentityExpr :=
  sumRows (fun i => .mul (constantRow a i) (constantRow b (j - i))) (j + 1)

theorem reduce_convolutionRow (p : ℕ) (a b : CoefficientRows) (j : ℕ) :
    (convolutionRow a b j).reduce p =
      C ((((.blocks a : BivariateIdentityExpr).reduce p) * ((.blocks b : BivariateIdentityExpr).reduce p)).coeff j) := by
  rw [convolutionRow, reduce_sumRows, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  simp only [reduce_mul, reduce_constantRow, map_mul]

/-- Use only rows present in the first input. This avoids evaluating a
large univariate coefficient for a term multiplied by a missing row. -/
def boundedConvolutionRow (a b : CoefficientRows) (j : ℕ) : BivariateIdentityExpr :=
  sumRows (fun i => .mul (constantRow a i) (constantRow b (j - i))) (min a.length (j + 1))

theorem reduce_boundedConvolutionRow (p : ℕ) (a b : CoefficientRows) (j : ℕ) :
    (boundedConvolutionRow a b j).reduce p =
      C ((((.blocks a : BivariateIdentityExpr).reduce p) * ((.blocks b : BivariateIdentityExpr).reduce p)).coeff j) := by
  rw [boundedConvolutionRow, reduce_sumRows, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  simp only [reduce_mul, reduce_constantRow, map_mul]
  apply Finset.sum_subset (Finset.range_subset.mpr (min_le_right _ _))
  intro i hi hnot
  simp only [Finset.mem_range] at hi hnot
  have hLength : a.length ≤ i := by omega
  have hZero : ((.blocks a : BivariateIdentityExpr).reduce p).coeff i = 0 := by
    rw [reduce_blocks, reduce_rows_coeff, List.getD_eq_default _ _ (by simpa using hLength)]
    simp [polynomialOfCoefficients]
  rw [hZero, map_zero, zero_mul]

/-- A checked prefix of the outer coefficients determines a bounded
bivariate polynomial. -/
theorem reduce_eq_of_coefficient_prefix (p n : ℕ) (a b : BivariateIdentityExpr)
    (ha : a.degreeBound ≤ n) (hb : b.degreeBound ≤ n)
    (h : ∀ j ≤ n, (a.reduce p).coeff j = (b.reduce p).coeff j) : a.reduce p = b.reduce p := by
  apply Polynomial.ext
  intro j
  by_cases hj : j ≤ n
  · exact h j hj
  · rw [coeff_eq_zero_of_natDegree_lt ((reduce_natDegree_le p a).trans_lt (ha.trans_lt (lt_of_not_ge hj))),
      coeff_eq_zero_of_natDegree_lt ((reduce_natDegree_le p b).trans_lt (hb.trans_lt (lt_of_not_ge hj)))]

end SaariVerification.BivariateIdentityExpr
