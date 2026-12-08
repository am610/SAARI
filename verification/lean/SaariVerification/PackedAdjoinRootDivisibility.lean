import SaariVerification.PolynomialPackReplay
import SaariVerification.CoefficientListReplay
import Mathlib.RingTheory.AdjoinRoot

namespace SaariVerification

open Polynomial

def coefficientRowsAbsSum (rows : List (List ℤ)) : ℕ :=
  (rows.map fun row => (row.map Int.natAbs).sum).sum

theorem packed_coefficientRowsAbsSum_le (step : ℕ) (rows : List (List ℤ)) :
    coefficientAbsSum (packBivariate step (bivariateOfCoefficientRows rows)) ≤ coefficientRowsAbsSum rows := by
  induction rows with
  | nil =>
    simp [bivariateOfCoefficientRows, polynomialOfCoefficients, coefficientRowsAbsSum]
  | cons row rows ih =>
    have he : packBivariate step (bivariateOfCoefficientRows (row :: rows)) =
        expand ℤ step (polynomialOfCoefficients row) + X * packBivariate step (bivariateOfCoefficientRows rows) := by
      change packBivariate step (C (polynomialOfCoefficients row) + X * bivariateOfCoefficientRows rows) = _
      rw [map_add, map_mul]
      simp [packBivariate]
    rw [he]
    have h₁ := (coefficientAbsSum_expand_le step (polynomialOfCoefficients row)).trans
      (coefficientAbsSum_polynomialOfCoefficients_le row)
    have h₂ := coefficientAbsSum_mul_le (X : ℤ[X]) (packBivariate step (bivariateOfCoefficientRows rows))
    rw [coefficientAbsSum_X, one_mul] at h₂
    exact (coefficientAbsSum_add_le _ _).trans (Nat.add_le_add h₁ (h₂.trans ih))

theorem coefficientAbsSum_pow_le (p : ℤ[X]) (n : ℕ) :
    coefficientAbsSum (p ^ n) ≤ coefficientAbsSum p ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : ℤ[X]) = C 1 from (map_one C).symm,
      coefficientAbsSum_C]
    decide
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientAbsSum_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem natDegree_coefficientRows_le (rows : List (List ℤ)) :
    (bivariateOfCoefficientRows rows).natDegree ≤ rows.length - 1 := by
  apply natDegree_polynomialOfCoefficients_le
  rw [List.length_map]
  omega

def packedRowsValue (step : ℕ) (base : ℤ) (rows : List (List ℤ)) : ℤ :=
  hornerCoefficients base (rows.map (hornerCoefficients (base ^ step)))

theorem eval_bivariateOfCoefficientRows_packed (step : ℕ) (base : ℤ) (rows : List (List ℤ)) :
    (bivariateOfCoefficientRows rows).eval₂ (evalRingHom (base ^ step)) base = packedRowsValue step base rows :=
  eval_bivariateOfCoefficientRows rows (base ^ step) base

/-- A packed integer calculation proves divisibility of a polynomial
over an adjoined profile root. The carry is a multiple of the profile
equation, which vanishes in the coefficient ring. -/
theorem adjoinRoot_dvd_of_packed_rows (modulus : List ℤ) (p d q carry : List (List ℤ))
    (power step : ℕ) (base : ℤ) (hBase : base ≠ 0)
    (hP : p.length - 1 < step) (hDQ : power * (d.length - 1) + (q.length - 1) < step)
    (hCarry : carry.length - 1 < step)
    (hBound : coefficientRowsAbsSum p + ((coefficientRowsAbsSum d ^ power * coefficientRowsAbsSum q) +
      (modulus.map Int.natAbs).sum * coefficientRowsAbsSum carry) < base.natAbs)
    (hReplay : packedRowsValue step base p =
      packedRowsValue step base d ^ power * packedRowsValue step base q +
        hornerCoefficients (base ^ step) modulus * packedRowsValue step base carry) :
    ((bivariateOfCoefficientRows d).map (AdjoinRoot.mk (polynomialOfCoefficients modulus))) ^ power ∣
      (bivariateOfCoefficientRows p).map (AdjoinRoot.mk (polynomialOfCoefficients modulus)) := by
  let H := polynomialOfCoefficients modulus
  let P := bivariateOfCoefficientRows p
  let D := bivariateOfCoefficientRows d
  let Q := bivariateOfCoefficientRows q
  let W := bivariateOfCoefficientRows carry
  let E := packBivariate step
  have hEq : P = D ^ power * Q + C H * W := by
    apply bivariate_eq_of_packed_eval step (by omega) base hBase P _
      ((natDegree_coefficientRows_le p).trans_lt hP)
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · exact (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le _
          (natDegree_coefficientRows_le d)) (natDegree_coefficientRows_le q))).trans_lt hDQ
      · exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_coefficientRows_le carry).trans_lt hCarry)
    · have hEH : E (C H) = expand ℤ step H := eval₂_C _ _
      change coefficientAbsSum (E P) + coefficientAbsSum (E (D ^ power * Q + C H * W)) < base.natAbs
      rw [map_add, map_mul, map_mul, map_pow, hEH]
      have hLeft := (coefficientAbsSum_mul_le (E D ^ power) (E Q)).trans
        (Nat.mul_le_mul ((coefficientAbsSum_pow_le (E D) power).trans
          (Nat.pow_le_pow_left (packed_coefficientRowsAbsSum_le step d) power))
          (packed_coefficientRowsAbsSum_le step q))
      have hRight := (coefficientAbsSum_mul_le (expand ℤ step H) (E W)).trans
        (Nat.mul_le_mul ((coefficientAbsSum_expand_le step H).trans
          (coefficientAbsSum_polynomialOfCoefficients_le modulus)) (packed_coefficientRowsAbsSum_le step carry))
      exact lt_of_le_of_lt (Nat.add_le_add (packed_coefficientRowsAbsSum_le step p)
        ((coefficientAbsSum_add_le _ _).trans (Nat.add_le_add hLeft hRight))) hBound
    · simpa only [P, D, Q, H, W, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
        coe_evalRingHom, AlgHom.coe_toRingHom, eval_polynomialOfCoefficients,
        eval_bivariateOfCoefficientRows_packed] using hReplay
  refine ⟨Q.map (AdjoinRoot.mk H), ?_⟩
  have he := congrArg (Polynomial.mapRingHom (AdjoinRoot.mk H)) hEq
  change P.map (AdjoinRoot.mk H) = (D ^ power * Q + C H * W).map (AdjoinRoot.mk H) at he
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, AdjoinRoot.mk_self, map_zero, zero_mul, add_zero] using he

end SaariVerification
