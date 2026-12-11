import SaariVerification.TrueTriplePositiveUniformInertia
import SaariVerification.TrueTripleNegativeUniformInertia
import Mathlib.Tactic

namespace SaariVerification.TrueTripleEliminants

variable {K : Type*} [Field K] [CharZero K]

private theorem offset_axis_signs (X Y : K) (hUnit : X ^ 2 + Y ^ 2 = 1) (hY : Y = 0) :
    X = 1 ∨ X = -1 := by
  rw [hY, zero_pow (by decide), add_zero] at hUnit
  have h : (X - 1) * (X + 1) = 0 := by linear_combination hUnit
  rcases mul_eq_zero.mp h with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)


/-- The uniform first-mode-zero branch is excluded by the reduced
twelfth, fifteenth, and eighteenth inertia equations. -/
theorem allPositive_uniform_inertia_false (w X Y spin : K)
    (hω : w ^ 2 + w + 1 = 0) (hUnit : X ^ 2 + Y ^ 2 = 1) :
    let z := -(2 * w + 1) * X / 3
    let v := spin ^ 2
    allPositiveInertia12 z v = 0 → allPositiveInertia18 z v = 0 →
    spin * Y * (513 * v * z - 1575 * z ^ 2 - 152 * z - 105) = 0 → False := by
  intro z v h12 h18 h15
  by_cases hSpin : spin = 0
  · have hV : v = 0 := by simp only [v, hSpin, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hV] at h12 h18
    exact allPositiveZeroSpin_inertia_false z h12 h18
  by_cases hY : Y = 0
  · rcases offset_axis_signs X Y hUnit hY with hx | hx
    · have hZ : z = -(2 * w + 1) / 3 := by simp only [z, hx, mul_one]
      rw [hZ] at h12 h18
      exact allPositivePositiveAxis_inertia_false w v hω h12 h18
    · have hZ : z = (2 * w + 1) / 3 := by simp only [z, hx, mul_neg, mul_one, neg_neg]
      rw [hZ] at h12 h18
      exact allPositiveNegativeAxis_inertia_false w v hω h12 h18
  have h := (mul_eq_zero.mp h15).resolve_left (mul_ne_zero hSpin hY)
  apply allPositiveNonzeroSpin_inertia_false z v _ h12 h18
  linear_combination h

/-- The uniform first-mode-zero branch is excluded by the reduced
twelfth, fifteenth, and eighteenth inertia equations. -/
theorem allNegative_uniform_inertia_false (w X Y spin : K)
    (hω : w ^ 2 + w + 1 = 0) (hUnit : X ^ 2 + Y ^ 2 = 1) :
    let z := -(2 * w + 1) * X / 3
    let v := spin ^ 2
    allNegativeInertia12 z v = 0 → allNegativeInertia18 z v = 0 →
    spin * Y * (513 * v * z - 1575 * z ^ 2 + 152 * z - 105) = 0 → False := by
  intro z v h12 h18 h15
  by_cases hSpin : spin = 0
  · have hV : v = 0 := by simp only [v, hSpin, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hV] at h12 h18
    exact allNegativeZeroSpin_inertia_false z h12 h18
  by_cases hY : Y = 0
  · rcases offset_axis_signs X Y hUnit hY with hx | hx
    · have hZ : z = -(2 * w + 1) / 3 := by simp only [z, hx, mul_one]
      rw [hZ] at h12 h18
      exact allNegativePositiveAxis_inertia_false w v hω h12 h18
    · have hZ : z = (2 * w + 1) / 3 := by simp only [z, hx, mul_neg, mul_one, neg_neg]
      rw [hZ] at h12 h18
      exact allNegativeNegativeAxis_inertia_false w v hω h12 h18
  have h := (mul_eq_zero.mp h15).resolve_left (mul_ne_zero hSpin hY)
  apply allNegativeNonzeroSpin_inertia_false z v _ h12 h18
  linear_combination h

end SaariVerification.TrueTripleEliminants
