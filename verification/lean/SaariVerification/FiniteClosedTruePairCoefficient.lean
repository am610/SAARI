import Mathlib.Data.Real.Irrational
import Mathlib.Tactic.LinearCombination

namespace SaariVerification

private theorem seventeen_not_nat_square : ¬ IsSquare (17 : ℕ) := by
  rintro ⟨n, hn⟩
  by_cases h : n ≤ 4
  · have he : n * n ≤ 4 * 4 := Nat.mul_le_mul h h
    omega
  · have h₅ : 5 ≤ n := by omega
    have he : 5 * 5 ≤ n * n := Nat.mul_le_mul h₅ h₅
    omega

/-- The candidate true-pair order polynomial has no rational ratio
of signed-length and time orders. -/
theorem closed_true_pair_order_polynomial_ne_zero (s N : ℤ) (hN : N ≠ 0) :
    13 * s ^ 2 - 11 * s * N + 2 * N ^ 2 ≠ 0 := by
  intro h
  have hI : Irrational (Real.sqrt ((17 : ℚ) : ℝ)) := by
    exact_mod_cast (irrational_sqrt_natCast_iff (n := 17)).mpr seventeen_not_nat_square
  have hNo : ¬ IsSquare (17 : ℚ) :=
    (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 17)).mp hI
  apply hNo
  let a : ℚ := (26 * (s : ℚ) - 11 * (N : ℚ)) / (N : ℚ)
  refine ⟨a, ?_⟩
  have hQ : (13 : ℚ) * (s : ℚ) ^ 2 - 11 * (s : ℚ) * (N : ℚ) + 2 * (N : ℚ) ^ 2 = 0 := by exact_mod_cast h
  dsimp only [a]
  field_simp [Int.cast_ne_zero.mpr hN]
  linear_combination -52 * hQ

set_option maxHeartbeats 8700000 in
/-- When the true pair and one nontrue edge are the only maximal
lengths, their two leading force balances are incompatible with
equal signed squares. The same coefficient comparison applies to
the four-edge and five-edge collision graphs. -/
theorem closed_true_pair_two_maximal_coefficients_false {K : Type*} [Field K] [CharZero K]
    (N s j : ℤ) (hN : N ≠ 0) (hj : j = 2 * N - 3 * s)
    (a A B C E β : K) (ha : a ≠ 0) (hβ : β ≠ 0)
    (hS₀ : A * C = β ^ 2) (hS₁ : B * E = β ^ 2) :
    let ell (l : ℤ) := a ^ 2 * (l : K) * ((l : K) - (N : K))
    ell j * A = B * β⁻¹ ^ 3 → ell (2 * s) * E = -(C * β⁻¹ ^ 3) → False := by
  intro ell hA hE
  have hSum : (ell j + ell (2 * s)) * β ^ 2 = 0 := by
    linear_combination C * hA + B * hE - ell j * hS₀ - ell (2 * s) * hS₁
  have hL := (mul_eq_zero.mp hSum).resolve_right (pow_ne_zero 2 hβ)
  have hEq : ell j + ell (2 * s) = a ^ 2 *
      (13 * (s : K) ^ 2 - 11 * (s : K) * (N : K) + 2 * (N : K) ^ 2) := by
    simp only [ell, hj, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hEq] at hL
  have hPoly := (mul_eq_zero.mp hL).resolve_left (pow_ne_zero 2 ha)
  exact closed_true_pair_order_polynomial_ne_zero s N hN (by exact_mod_cast hPoly)

end SaariVerification
