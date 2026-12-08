import Mathlib.Tactic

namespace SaariVerification

/-- The linearized true-triple recurrence at positive divided
degree is invertible except at twice the ramification order. -/
theorem true_triple_positive_indicial_coefficients_zero {K : Type*} [Field K] [CharZero K]
    (m j : ℕ) (hm : 0 < m) (hj : 0 < j) (hRes : j ≠ 2 * m)
    (x y : K)
    (hX : ((j : K) + 2 * (m : K)) * ((j : K) - (m : K)) * x = (m : K) ^ 2 * (x + 3 * y))
    (hY : ((j : K) + 2 * (m : K)) * ((j : K) - (m : K)) * y = (m : K) ^ 2 * (3 * x + y)) :
    x = 0 ∧ y = 0 := by
  let p := (j : K)
  let q := (m : K)
  let L := (p + 2 * q) * (p - q) - q ^ 2
  have hX' : L * x - 3 * q ^ 2 * y = 0 := by
    dsimp only [L, p, q]
    linear_combination hX
  have hY' : L * y - 3 * q ^ 2 * x = 0 := by
    dsimp only [L, p, q]
    linear_combination hY
  have hF : L ^ 2 - 9 * q ^ 4 = (p - 2 * q) * (p + 3 * q) * p * (p + q) := by
    dsimp only [L]
    ring
  have hNZ : (p - 2 * q) * (p + 3 * q) * p * (p + q) ≠ 0 := by
    have h₀ : p - 2 * q ≠ 0 := sub_ne_zero.mpr (by
      dsimp only [p, q]
      exact_mod_cast hRes)
    have h₁ : p + 3 * q ≠ 0 := by
      change (j : K) + 3 * (m : K) ≠ 0
      exact_mod_cast (show j + 3 * m ≠ 0 by omega)
    have h₂ : p ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    have h₃ : p + q ≠ 0 := by
      change (j : K) + (m : K) ≠ 0
      exact_mod_cast (show j + m ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₂) h₃
  have hx : (L ^ 2 - 9 * q ^ 4) * x = 0 := by linear_combination L * hX' + 3 * q ^ 2 * hY'
  have hy : (L ^ 2 - 9 * q ^ 4) * y = 0 := by linear_combination L * hY' + 3 * q ^ 2 * hX'
  rw [hF] at hx hy
  exact ⟨(mul_eq_zero.mp hx).resolve_left hNZ, (mul_eq_zero.mp hy).resolve_left hNZ⟩

end SaariVerification
