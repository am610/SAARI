import SaariVerification.PowerSeriesFirstInverseCube
import Mathlib.Algebra.BigOperators.Fin

namespace SaariVerification

open PowerSeries
open scoped PowerSeries BigOperators

/-- When the first two symmetric sums vanish, each reciprocal cube
is the common product. -/
theorem cubic_triangle_reciprocal_cubes_eq {K : Type*} [CommRing K] (z : Fin 3 → K)
    (hSum : (∑ i, z i) = 0) (hPair : z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0) :
    ∀ i, z i ^ 3 = z 0 * z 1 * z 2 := by
  rw [Fin.sum_univ_three] at hSum
  intro i
  fin_cases i
  · change z 0 ^ 3 = z 0 * z 1 * z 2
    linear_combination z 0 ^ 2 * hSum - z 0 * hPair
  · change z 1 ^ 3 = z 0 * z 1 * z 2
    linear_combination z 1 ^ 2 * hSum - z 1 * hPair
  · change z 2 ^ 3 = z 0 * z 1 * z 2
    linear_combination z 2 ^ 2 * hSum - z 2 * hPair

set_option maxHeartbeats 3800000 in
/-- The inner potential of a cubic-root triangle has zero constant
term after its first transverse force correction. -/
theorem cubic_triangle_inner_potential_constant_coeff_zero {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (hn : 0 < n) (C κ : K) (hC : C ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i)
    (hXGap : ∀ i j, 0 < j → j < n → coeff K j (x i) = 0)
    (hYGap : ∀ i j, 0 < j → j < n → coeff K j (y i) = 0)
    (hPotential : (∑ i, (constantCoeff K (u i : K⟦X⟧))⁻¹) = 0)
    (hDX : ∀ i, C * coeff K n (x i) = 3 * κ * constantCoeff K (x i))
    (hDY : ∀ i, 3 * C * coeff K n (y i) = -3 * κ * constantCoeff K (y i)) :
    (∑ i, coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = 0 := by
  let ρ := constantCoeff K
  let β (i : Fin 3) := ρ (u i : K⟦X⟧)
  have hBeta (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hSq₀ (i : Fin 3) : β i ^ 2 = ρ (x i) * ρ (y i) := by
    simpa only [map_pow, map_mul] using congrArg ρ (hSq i)
  have hReciprocal (i : Fin 3) : C * coeff K n (↑(u i)⁻¹ : K⟦X⟧) = -κ * (β i)⁻¹ := by
    have hMul := powerSeries_mul_first_positive_coeff (x i) (y i) n hn (hXGap i) (hYGap i)
    have hS : C * coeff K n ((u i : K⟦X⟧) ^ 2) = 2 * κ * β i ^ 2 := by
      rw [hSq i, hMul.2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hSq₀ i]
      calc
        _ = (ρ (x i) / (3 : K)) * (3 * C * coeff K n (y i)) + (C * coeff K n (x i)) * ρ (y i) := by ring
        _ = _ := by rw [hDX i, hDY i]; ring
    have hGap : ∀ j, 0 < j → j < n → coeff K j ((u i : K⟦X⟧) ^ 2) = 0 := by
      rw [hSq i]
      exact hMul.1
    have hCorrection := (powerSeries_reciprocal_first_positive_coeff_of_square (u i) n hn hGap).2
    calc
      _ = -(1 / 2 : K) * (β i)⁻¹ ^ 3 * (C * coeff K n ((u i : K⟦X⟧) ^ 2)) := by rw [hCorrection]; ring
      _ = _ := by rw [hS]; field_simp [hBeta i] <;> ring
  apply mul_left_cancel₀ hC
  rw [mul_zero, Finset.mul_sum]
  have hPot : (∑ i, (β i)⁻¹) = 0 := hPotential
  simp only [hReciprocal, ← Finset.mul_sum, hPot, mul_zero]

end SaariVerification
