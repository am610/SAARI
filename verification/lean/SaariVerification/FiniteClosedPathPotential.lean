import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

open scoped LaurentSeries

set_option maxHeartbeats 5400000 in
/-- The first difference of the two maximal squared lengths is
fixed by the signed reciprocal of the middle path edge. -/
theorem closed_alternating_path_squared_correction {K : Type*} [Field K] [CharZero K]
    (s m : ℤ) (hm : 0 < m) (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (r₀ r₁ r₂ : K⸨X⸩)
    (h₀ : LaurentTermAt r₀ s β) (h₁ : LaurentTermAt r₁ m γ) (h₂ : LaurentTermAt r₂ s (-β))
    (hPot : LaurentTermAt (r₀⁻¹ + r₁⁻¹ + r₂⁻¹) 0 ((r₀⁻¹ + r₁⁻¹ + r₂⁻¹).coeff 0)) :
    LaurentTermAt (r₀ ^ 2 - r₂ ^ 2) (3 * s - m) (2 * β ^ 3 * γ⁻¹) := by
  have hInv := (hPot.earlier (neg_lt_zero.mpr hm)).sub (h₁.inv hγ)
  have he : r₀⁻¹ + r₁⁻¹ + r₂⁻¹ - r₁⁻¹ = r₀⁻¹ + r₂⁻¹ := by abel
  rw [he, zero_sub] at hInv
  have hAdd := (hInv.mul h₀).mul h₂
  have hNZ₀ : r₀ ≠ 0 := h₀.ne_zero hβ
  have hNZ₂ : r₂ ≠ 0 := h₂.ne_zero (neg_ne_zero.mpr hβ)
  have hProd : (r₀⁻¹ + r₂⁻¹) * r₀ * r₂ = r₀ + r₂ := by
    rw [add_mul, add_mul, inv_mul_cancel₀ hNZ₀, one_mul,
      mul_comm r₂⁻¹ r₀, mul_assoc r₀, inv_mul_cancel₀ hNZ₂, mul_one, add_comm]
  rw [hProd] at hAdd
  have hDiff := (h₀.sub h₂).mul hAdd
  have hSquares : (r₀ - r₂) * (r₀ + r₂) = r₀ ^ 2 - r₂ ^ 2 := by ring
  rw [hSquares] at hDiff
  convert hDiff using 1
  · omega
  · ring

set_option maxHeartbeats 4800000 in
/-- The signed inverse-cube sum at the maximal ends starts at the
order of the middle reciprocal times the two leading end weights. -/
theorem closed_alternating_path_inverse_cube_correction {K : Type*} [Field K] [CharZero K]
    (s m : ℤ) (hm : 0 < m) (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (r₀ r₁ r₂ : K⸨X⸩)
    (h₀ : LaurentTermAt r₀ s β) (h₁ : LaurentTermAt r₁ m γ) (h₂ : LaurentTermAt r₂ s (-β))
    (hPot : LaurentTermAt (r₀⁻¹ + r₁⁻¹ + r₂⁻¹) 0 ((r₀⁻¹ + r₁⁻¹ + r₂⁻¹).coeff 0)) :
    LaurentTermAt (r₀⁻¹ ^ 3 + r₂⁻¹ ^ 3) (-2 * s - m) (-3 * β⁻¹ ^ 2 * γ⁻¹) := by
  have hP := (hPot.earlier (neg_lt_zero.mpr hm)).sub (h₁.inv hγ)
  have he : r₀⁻¹ + r₁⁻¹ + r₂⁻¹ - r₁⁻¹ = r₀⁻¹ + r₂⁻¹ := by abel
  rw [he, zero_sub] at hP
  have hA := h₀.inv hβ
  have hB := h₂.inv (neg_ne_zero.mpr hβ)
  rw [inv_neg] at hB
  have hProd := hA.mul hB
  rw [show -s + -s = 2 * -s by omega] at hProd
  have hTerm := hP.mul ((hA.sq.sub hProd).add hB.sq)
  rw [show (r₀⁻¹ + r₂⁻¹) * (r₀⁻¹ ^ 2 - r₀⁻¹ * r₂⁻¹ + r₂⁻¹ ^ 2) =
    r₀⁻¹ ^ 3 + r₂⁻¹ ^ 3 by ring] at hTerm
  convert hTerm using 1
  · omega
  · ring

end SaariVerification
