import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- A centered three-body parallel correction has its two cube-root
Fourier modes, with coefficients given by the inverse transformation. -/
theorem true_triple_parallel_modes (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (v : Fin 3 → K) (h : ∑ i, v i = 0) :
    let ζ : Fin 3 → K := ![1, ω, ω ^ 2]
    let P := (v 0 + ω ^ 2 * v 1 + ω * v 2) / 3
    let Q := (v 0 + ω * v 1 + ω ^ 2 * v 2) / 3
    (∀ i, v i = P * ζ i + Q * ζ i ^ 2) ∧ ∑ i, ζ i * v i = 3 * Q := by
  intro ζ P Q
  have h₁ : ω + ω ^ 2 = -1 := by linear_combination hω
  have h₂ : ω ^ 2 + ω = -1 := by linear_combination hω
  have h₃ : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h₄ : ω ^ 4 = ω := by rw [pow_succ, h₃, one_mul]
  rw [Fin.sum_univ_three] at h
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · change v 0 = P * 1 + Q * 1 ^ 2
      calc
        _ = (2 * v 0 - v 1 - v 2) / 3 := by linear_combination h / 3
        _ = (2 * v 0 + (ω + ω ^ 2) * v 1 + (ω + ω ^ 2) * v 2) / 3 := by rw [h₁]; ring
        _ = _ := by dsimp only [P, Q]; ring
    · change v 1 = P * ω + Q * ω ^ 2
      calc
        _ = (-v 0 + 2 * v 1 - v 2) / 3 := by linear_combination h / 3
        _ = ((ω + ω ^ 2) * v 0 + (2 * ω ^ 3) * v 1 + (ω ^ 2 + ω ^ 4) * v 2) / 3 := by
          rw [h₁, h₃, h₄, h₂]
          ring
        _ = _ := by dsimp only [P, Q]; ring
    · change v 2 = P * ω ^ 2 + Q * (ω ^ 2) ^ 2
      calc
        _ = (-v 0 - v 1 + 2 * v 2) / 3 := by linear_combination h / 3
        _ = ((ω ^ 2 + ω ^ 4) * v 0 + (ω ^ 4 + ω ^ 5) * v 1 + (ω ^ 3 + ω ^ 6) * v 2) / 3 := by
          have h₅ : ω ^ 5 = ω ^ 2 := by rw [pow_succ, h₄, pow_two]
          have h₆ : ω ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h₃, one_pow]
          rw [h₄, h₅, h₂, h₁, h₃, h₆]
          ring
        _ = _ := by dsimp only [P, Q]; ring
  · rw [Fin.sum_univ_three]
    change 1 * v 0 + ω * v 1 + ω ^ 2 * v 2 = 3 * Q
    dsimp only [Q]
    ring

/-- Passing from the two circular components to Cartesian
coordinates turns the opposite exterior velocity ratios into one spin. -/
theorem true_triple_exterior_cartesian_data (ι p q V W : K)
    (hι : ι ^ 2 = -1) (hUnit : p * q = 1) (hTangent : q * V + p * W = 0) :
    let x := (p + q) / 2
    let y := (p - q) / (2 * ι)
    let spin := V / (ι * p)
    x ^ 2 + y ^ 2 = 1 ∧ (V + W) / 2 = -spin * y ∧ (V - W) / (2 * ι) = spin * x ∧ V * W = spin ^ 2 := by
  intro x y spin
  have hi : ι ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ (0 : ℕ))] at hι; exact neg_ne_zero.mpr one_ne_zero hι.symm
  have hp : p ≠ 0 := left_ne_zero_of_mul (hUnit.trans_ne one_ne_zero)
  have hV : V = ι * spin * p := by
    dsimp only [spin]
    field_simp [hi, hp] <;> ring
  have hW : W = -ι * spin * q := by
    apply mul_left_cancel₀ hp
    rw [hV] at hTangent
    linear_combination hTangent
  have hI : ι⁻¹ = -ι := by
    apply mul_left_cancel₀ hi
    rw [mul_inv_cancel₀ hi, mul_neg, ← pow_two, hι, neg_neg]
  have hy : y = -(p - q) * ι / 2 := by
    dsimp only [y]
    rw [div_eq_mul_inv, mul_inv_rev, hI]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]
    dsimp only [x]
    rw [div_pow, div_pow, mul_pow, hι]
    linear_combination hUnit
  · rw [hy, hV, hW]
    ring
  · rw [hV, hW]
    dsimp only [x]
    rw [div_eq_mul_inv, mul_inv_rev, hI]
    linear_combination -(spin * (p + q)) / 2 * hι
  · rw [hV, hW]
    calc
      _ = -(ι ^ 2) * spin ^ 2 * (p * q) := by ring
      _ = _ := by rw [hι, neg_neg, one_mul, hUnit, mul_one]

end SaariVerification
