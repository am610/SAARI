import SaariVerification.FiniteTriangleConicSeed
import Mathlib.Tactic

namespace SaariVerification

/-- The boundary product in the exterior conic slope and scale. The
last factor is the numerator of the nonzero exterior position. -/
def finiteTriangleConicBoundary {K : Type*} [CommRing K] (dX x c q h : K) : K :=
  let D := 1 - c * q ^ 2
  let U := 2 * c * q - c * q ^ 2 - 1
  let V := 1 + c * q ^ 2 - 2 * q
  h * D * U * V * q * (q - 1) * (c * q - 1) * (x * (U ^ 2 - D ^ 2) + dX * D ^ 2)

set_option maxHeartbeats 5000000 in
/-- Clearing the noncubic conic seed's denominators gives a nonzero
boundary product at every chart admitted by the physical reduction. -/
theorem finiteTriangleConicBoundary_ne_zero {K : Type*} [Field K] (dX x c q h : K)
    (hdX : dX ≠ 0) (hh : h ≠ 0) :
    let D := 1 - c * q ^ 2
    let U := 2 * c * q - c * q ^ 2 - 1
    let V := 1 + c * q ^ 2 - 2 * q
    let b := ((U / D) ^ 2 - 1) / dX
    let a := x + b⁻¹
    D ≠ 0 → U / D ≠ 0 → V / D ≠ 0 → b ≠ 0 → a ≠ 0 → finiteTriangleConicBoundary dX x c q h ≠ 0 := by
  intro D U V b a hD hu hv hb ha
  have hU : U ≠ 0 := fun hz => hu (by rw [hz, zero_div])
  have hV : V ≠ 0 := fun hz => hv (by rw [hz, zero_div])
  have hB : b * dX * D ^ 2 = U ^ 2 - D ^ 2 := by
    dsimp only [b]
    field_simp [hD, hdX] <;> ring
  have hDiff : U ^ 2 - D ^ 2 ≠ 0 := by
    rw [← hB]
    exact mul_ne_zero (mul_ne_zero hb hdX) (pow_ne_zero 2 hD)
  have hFactor : U ^ 2 - D ^ 2 = -(4 : K) * c * q * (q - 1) * (c * q - 1) := by
    dsimp only [U, D]
    ring
  have hq : q ≠ 0 := by intro he; rw [hFactor, he, mul_zero, zero_mul, zero_mul] at hDiff; exact hDiff rfl
  have hq₁ : q - 1 ≠ 0 := by intro he; rw [hFactor, he, mul_zero, zero_mul] at hDiff; exact hDiff rfl
  have hc : c * q - 1 ≠ 0 := by intro he; rw [hFactor, he, mul_zero] at hDiff; exact hDiff rfl
  have hA : x * (U ^ 2 - D ^ 2) + dX * D ^ 2 = a * b * dX * D ^ 2 := by
    rw [← hB]
    dsimp only [a]
    rw [add_mul, inv_mul_cancel₀ hb, add_mul, one_mul, add_mul]
    ring
  have hN : x * (U ^ 2 - D ^ 2) + dX * D ^ 2 ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hdX) (pow_ne_zero 2 hD)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hh hD) hU) hV) hq) hq₁) hc) hN

/-- The eight golden-profile factors used by the exact resultants. -/
def finiteTriangleGoldenBoundary {K : Type*} [Field K] (φ q : K) : K :=
  q * (q - 1) * (q - φ) * (q - φ + 1) * (q + φ - 2) *
    (q ^ 2 - φ + 1) * (q ^ 2 + (2 - 2 * φ) * q + φ - 1) *
      (q ^ 4 - (4 / 3 : K) * φ * q ^ 3 + ((10 / 3 : K) - (2 / 3 : K) * φ) * q ^ 2 -
        (4 / 3 : K) * q + 2 - φ)

set_option maxHeartbeats 6500000 in
/-- The golden boundary factors multiply to the actual conic boundary
up to the scale and a power of the golden-ratio parameter. -/
theorem finiteTriangle_conicBoundary_golden {K : Type*} [Field K] [CharZero K] (φ q h : K)
    (hφ : φ ^ 2 - φ - 1 = 0) :
    finiteTriangleConicBoundary (1 + φ) ((1 + 2 * φ) / 3) φ q h = h * φ ^ 8 * finiteTriangleGoldenBoundary φ q := by
  have hD : 1 - φ * q ^ 2 = -φ * (q ^ 2 - φ + 1) := by linear_combination -hφ
  have hU : 2 * φ * q - φ * q ^ 2 - 1 = -φ * (q - φ) * (q + φ - 2) := by
    linear_combination (1 - φ) * hφ
  have hV : 1 + φ * q ^ 2 - 2 * q = φ * (q ^ 2 + (2 - 2 * φ) * q + φ - 1) := by
    linear_combination (2 * q - 1) * hφ
  have hC : φ * q - 1 = φ * (q - φ + 1) := by linear_combination hφ
  have hN : ((1 + 2 * φ) / 3) * ((2 * φ * q - φ * q ^ 2 - 1) ^ 2 - (1 - φ * q ^ 2) ^ 2) +
      (1 + φ) * (1 - φ * q ^ 2) ^ 2 = (3 * φ + 2) *
      (q ^ 4 - (4 / 3 : K) * φ * q ^ 3 + ((10 / 3 : K) - (2 / 3 : K) * φ) * q ^ 2 -
        (4 / 3 : K) * q + 2 - φ) := by
    have h := (show φ ^ 2 = φ + 1 by linear_combination hφ)
    have h₃ : φ ^ 3 = 2 * φ + 1 := by rw [pow_succ, h]; linear_combination hφ
    ring_nf
    simp only [h, h₃, mul_add, mul_one]
    ring
  have hPow : φ ^ 4 = 3 * φ + 2 := by
    have h := (show φ ^ 2 = φ + 1 by linear_combination hφ)
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h]
    linear_combination hφ
  unfold finiteTriangleConicBoundary finiteTriangleGoldenBoundary
  dsimp only
  rw [hN, hD, hU, hV, hC, ← hPow]
  ring

end SaariVerification
