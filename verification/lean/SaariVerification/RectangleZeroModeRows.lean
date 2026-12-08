import SaariVerification.RectangleCriticalCramer
import SaariVerification.RectangleFifthInertia

namespace SaariVerification.NewtonianTrajectory

open RectangleCertificates

noncomputable section

/-- Eliminate the surviving checkerboard square from the second and
fourth inertia derivatives in the chart `P = 0`. -/
def rectangleZeroPQuadratic (a b h k g B C : ℂ) : ℂ :=
  b ^ 2 * (12 * g ^ 5 * a ^ 2 - g ^ 3 - k ^ 3 - (2 * k ^ 3 - h ^ 3)) * B ^ 2 +
    24 * g ^ 5 * a ^ 2 * b ^ 2 * B * C +
    a ^ 2 * (12 * g ^ 5 * b ^ 2 - g ^ 3 - h ^ 3 - (2 * k ^ 3 - h ^ 3)) * C ^ 2

theorem rectangle_zeroP_rows (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (B C Q : ℂ)
    (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![B, C, 0, Q] : Fin 4 → ℂ)
      (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n) = 0) :
    let h := (2 * (a : ℂ))⁻¹
    let k := (2 * (b : ℂ))⁻¹
    let g := (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹
    Q ^ 2 = (h + k + g) / 2 - (b : ℂ) ^ 2 * B ^ 2 - (a : ℂ) ^ 2 * C ^ 2 ∧
    rectangleZeroPQuadratic a b h k g B C = -rectangleCramerNumerator a b h k g k h / 128 := by
  intro h k g
  let m : Fin 4 → ℂ := ![B, C, 0, Q]
  have hB : m 0 = B := rfl
  have hC : m 1 = C := rfl
  have hP : m 2 = 0 := rfl
  have hQ : m 3 = Q := rfl
  obtain ⟨h₂, h₄, _⟩ := rectangle_inertia_two_four_five a b ha hb m
  dsimp only at h₂ h₄
  rw [hTests 2 (Or.inl rfl), mul_zero, hB, hC, hP, hQ] at h₂
  rw [hTests 4 (Or.inr rfl), mul_zero, hB, hC, hP, hQ] at h₄
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add, zero_mul, add_zero] at h₂ h₄
  have hSide : (b : ℂ) ^ 2 * k ^ 2 = 1 / 4 := by
    have h₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    dsimp only [k]
    field_simp
    ring
  have hN : 12 * k ^ 5 * (b : ℂ) ^ 2 = 3 * k ^ 3 := by
    linear_combination 12 * k ^ 3 * hSide
  change 0 = 8 * ((b : ℂ) ^ 2 * B ^ 2 + (a : ℂ) ^ 2 * C ^ 2 + Q ^ 2) - 4 * (h + k + g) at h₂
  change 0 = 16 * (b : ℂ) ^ 2 * (12 * g ^ 5 * (a : ℂ) ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 +
    384 * g ^ 5 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 * B * C +
    16 * (a : ℂ) ^ 2 * (12 * g ^ 5 * (b : ℂ) ^ 2 - g ^ 3 - h ^ 3) * C ^ 2 +
    16 * (12 * k ^ 5 * (b : ℂ) ^ 2 - h ^ 3 - k ^ 3) * Q ^ 2 +
    32 * ((a : ℂ) ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + (b : ℂ) ^ 2 * (k ^ 3 + g ^ 3) ^ 2) at h₄
  rw [hN] at h₄
  constructor
  · linear_combination -(1 / 8 : ℂ) * h₂
  · unfold rectangleZeroPQuadratic rectangleCramerNumerator
    linear_combination -(1 / 16 : ℂ) * h₄ + ((2 * k ^ 3 - h ^ 3) / 8) * h₂

/-- When the remaining linear velocity `B` is nonzero, the two rows
form a Cramer system with ratio `C / B` and unknown `B²`. -/
theorem rectangle_zeroP_ratio_rows (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (B C Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![B, C, 0, Q] : Fin 4 → ℂ)
      (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n) = 0) :
    let h := (2 * (a : ℂ))⁻¹
    let k := (2 * (b : ℂ))⁻¹
    let g := (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹
    let t := C / B
    Q ^ 2 = (h + k + g) / 2 - ((b : ℂ) ^ 2 + (a : ℂ) ^ 2 * t ^ 2) * B ^ 2 ∧
    rectangleZeroPQuadratic a b h k g 1 t * B ^ 2 = -rectangleCramerNumerator a b h k g k h / 128 := by
  intro h k g t
  obtain ⟨hQ, hRow⟩ := rectangle_zeroP_rows a b ha hb B C Q hTests
  change Q ^ 2 = (h + k + g) / 2 - (b : ℂ) ^ 2 * B ^ 2 - (a : ℂ) ^ 2 * C ^ 2 at hQ
  change rectangleZeroPQuadratic a b h k g B C = -rectangleCramerNumerator a b h k g k h / 128 at hRow
  have hRatio : C = t * B := (div_mul_cancel₀ C hB).symm
  rw [hRatio] at hQ hRow
  constructor
  · linear_combination hQ
  · unfold rectangleZeroPQuadratic at hRow ⊢
    linear_combination hRow

end

end SaariVerification.NewtonianTrajectory
