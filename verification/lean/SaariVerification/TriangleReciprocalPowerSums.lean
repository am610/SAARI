import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4600000 in
/-- Three nonzero reciprocal roots of a trace-zero cubic have an
explicit fifth reciprocal power sum. -/
theorem triangle_sum_inverse_fifth {K : Type*} [Field K] [CharZero K]
    (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hZ : ∑ i, z i = 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    (∑ i, (z i)⁻¹ ^ 5) = (q / s) ^ 5 + 5 * s⁻¹ * (q / s) ^ 2 := by
  intro q s
  let v (i : Fin 3) := (z i)⁻¹
  let μ := q / s
  let P (j : ℕ) := ∑ i, v i ^ j
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (hz 0) (hz 1)) (hz 2)
  have hZ' := hZ
  rw [Fin.sum_univ_three] at hZ'
  have hv₁ : v 0 + v 1 + v 2 = μ := by
    dsimp only [v, μ, q, s]
    field_simp [hz 0, hz 1, hz 2]
    ring
  have hv₂ : v 0 * v 1 + v 1 * v 2 + v 2 * v 0 = 0 := by
    dsimp only [v]
    field_simp [hz 0, hz 1, hz 2]
    linear_combination z 0 * z 1 * z 2 * hZ'
  have h0 : P 0 = 3 := by norm_num [P, Fin.sum_univ_three]
  have h1 : P 1 = μ := by simpa only [P, pow_one, Fin.sum_univ_three] using hv₁
  have h2 : P 2 = μ ^ 2 := by
    rw [← hv₁, show P 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 from Fin.sum_univ_three _]
    linear_combination -2 * hv₂
  have hz_root (i : Fin 3) : z i ^ 3 + q * z i - s = 0 := by
    fin_cases i
    · change z 0 ^ 3 + q * z 0 - s = 0
      dsimp only [q, s]
      linear_combination z 0 ^ 2 * hZ'
    · change z 1 ^ 3 + q * z 1 - s = 0
      dsimp only [q, s]
      linear_combination z 1 ^ 2 * hZ'
    · change z 2 ^ 3 + q * z 2 - s = 0
      dsimp only [q, s]
      linear_combination z 2 ^ 2 * hZ'
  have hv_root (i : Fin 3) : v i ^ 3 = μ * v i ^ 2 + s⁻¹ := by
    have hProd : z i * v i = 1 := mul_inv_cancel₀ (hz i)
    have h₃ : z i ^ 3 * v i ^ 3 = 1 := by rw [← mul_pow, hProd, one_pow]
    have h₂ : z i ^ 3 * v i ^ 2 = z i := by
      calc
        _ = z i * (z i * v i) ^ 2 := by ring
        _ = _ := by rw [hProd, one_pow, mul_one]
    apply mul_left_cancel₀ (pow_ne_zero 3 (hz i))
    rw [h₃, mul_add, mul_left_comm (z i ^ 3) μ, h₂]
    have h := hz_root i
    have hSum : q * z i + z i ^ 3 = s := by linear_combination h
    calc
      1 = s * s⁻¹ := (mul_inv_cancel₀ hs).symm
      _ = (q * z i + z i ^ 3) * s⁻¹ := by rw [hSum]
      _ = μ * z i + z i ^ 3 * s⁻¹ := by dsimp only [μ]; rw [div_eq_mul_inv]; ring
  have hStep (j : ℕ) : P (j + 3) = μ * P (j + 2) + s⁻¹ * P j := by
    dsimp only [P]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, hv_root i, pow_add]
    ring
  have h3 : P 3 = μ ^ 3 + 3 * s⁻¹ := by
    have h : P 3 = μ * P 2 + s⁻¹ * P 0 := hStep 0
    rw [h2, h0] at h
    linear_combination h
  have h4 : P 4 = μ ^ 4 + 4 * s⁻¹ * μ := by
    have h : P 4 = μ * P 3 + s⁻¹ * P 1 := hStep 1
    rw [h3, h1] at h
    linear_combination h
  have h : P 5 = μ * P 4 + s⁻¹ * P 2 := hStep 2
  rw [h4, h2] at h
  change P 5 = μ ^ 5 + 5 * s⁻¹ * μ ^ 2
  linear_combination h

end SaariVerification
