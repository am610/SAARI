import SaariVerification.FiniteTransverseTriangleResonance
import SaariVerification.PowerSeriesFirstInverseCube

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

private theorem transverse_triangle_force_coefficient_identity {K : Type*} [Field K] [CharZero K]
    (β X Y x y C Fx Fy : K) (hβ : β ≠ 0) (hY : Y ≠ 0)
    (hSq : β ^ 2 = X * Y) (hx : C * x = -Fx) (hy : 3 * C * y = Fy) :
    (4 * C) * (β⁻¹ ^ 3 * x + (-(3 / 2 : K) * β⁻¹ ^ 5 * (X * y + x * Y)) * X) =
      (2 * β⁻¹ ^ 3 * (Y * Fx - X * Fy)) / Y := by
  apply mul_right_cancel₀ hY
  rw [div_mul_cancel₀ _ hY]
  have hInv : β⁻¹ ^ 5 * (X * Y) = β⁻¹ ^ 3 := by rw [← hSq]; field_simp [hβ] <;> ring
  calc
    _ = 4 * C * (β⁻¹ ^ 3 * x * Y + (-(3 / 2 : K)) * (β⁻¹ ^ 5 * (X * Y)) * (X * y + x * Y)) := by ring
    _ = 2 * β⁻¹ ^ 3 * (-C * x * Y - 3 * C * y * X) := by rw [hInv]; ring
    _ = _ := by linear_combination -2 * β⁻¹ ^ 3 * Y * hx - 2 * β⁻¹ ^ 3 * X * hy

set_option maxHeartbeats 5400000 in
/-- The first signed reciprocal corrections give equal resonant force
corrections once the three edge coefficients agree. -/
theorem transverse_triangle_resonant_corrections_eq_of_powerSeries_coefficients {K : Type*}
    [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) (C : K)
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i)
    (hXGap : ∀ i j, 0 < j → j < n → coeff K j (x i) = 0)
    (hYGap : ∀ i j, 0 < j → j < n → coeff K j (y i) = 0) :
    let ρ := constantCoeff K
    let β (i : Fin 3) := ρ (u i : K⟦X⟧)
    let z (i : Fin 3) := (β i)⁻¹
    let v (i : Fin 3) := (↑(u i)⁻¹ : K⟦X⟧) ^ 3
    let force (w : Fin 3 → K) (i : Fin 3) :=
      -2 * z i ^ 3 * w i + z (i + 1) ^ 3 * w (i + 1) + z (i + 2) ^ 3 * w (i + 2)
    let correction (i : Fin 3) := (2 * z i ^ 3 *
      (ρ (y i) * force (ρ ∘ x) i - ρ (x i) * force (ρ ∘ y) i)) / ρ (y i)
    (∀ i, C * coeff K n (x i) = -force (ρ ∘ x) i) →
    (∀ i, 3 * C * coeff K n (y i) = force (ρ ∘ y) i) →
    (∀ i, coeff K n (v i * x i) = coeff K n (v 0 * x 0)) →
    ∀ i, correction i = correction 0 := by
  intro ρ β z v force correction hX hY hCoeff
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hProduct (i : Fin 3) : β i ^ 2 = ρ (x i) * ρ (y i) := by
    simpa only [map_pow, map_mul] using congrArg ρ (hSq i)
  have hY₀ (i : Fin 3) : ρ (y i) ≠ 0 := right_ne_zero_of_mul
    (fun h => pow_ne_zero 2 (hβ i) ((hProduct i).trans h))
  have hCorr (i : Fin 3) : (4 * C) * coeff K n (v i * x i) =
      (2 * z i ^ 3 * (ρ (y i) * force (ρ ∘ x) i - ρ (x i) * force (ρ ∘ y) i)) / ρ (y i) := by
    have hMul := powerSeries_mul_first_positive_coeff (x i) (y i) n hn (hXGap i) (hYGap i)
    have hSquareGap : ∀ j, 0 < j → j < n → coeff K j ((u i : K⟦X⟧) ^ 2) = 0 := by
      rw [hSq i]
      exact hMul.1
    have hV := powerSeries_inverse_cube_first_positive_coeff (u i) n hn hSquareGap
    have hv₀ : ρ (v i) = (β i)⁻¹ ^ 3 := by
      change ρ ((↑(u i)⁻¹ : K⟦X⟧) ^ 3) = _
      rw [map_pow, map_units_inv]
    have hVX := (powerSeries_mul_first_positive_coeff (v i) (x i) n hn hV.1 (hXGap i)).2
    have hVₙ : coeff K n (v i) = -(3 / 2 : K) * (β i)⁻¹ ^ 5 *
        (ρ (x i) * coeff K n (y i) + coeff K n (x i) * ρ (y i)) := by
      have he := hV.2
      change coeff K n (v i) = -(3 / 2 : K) * (β i)⁻¹ ^ 5 * coeff K n ((u i : K⟦X⟧) ^ 2) at he
      rw [hSq i, hMul.2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at he
      exact he
    rw [hVX, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hv₀, hVₙ]
    exact transverse_triangle_force_coefficient_identity (β i) (ρ (x i)) (ρ (y i))
      (coeff K n (x i)) (coeff K n (y i)) C (force (ρ ∘ x) i) (force (ρ ∘ y) i)
      (hβ i) (hY₀ i) (hProduct i) (hX i) (hY i)
  intro i
  exact (hCorr i).symm.trans ((congrArg (fun a : K => (4 * C) * a) (hCoeff i)).trans (hCorr 0))

set_option maxHeartbeats 5400000 in
/-- The first corrected inverse-cube forces yield the reciprocal
profile constraint once the three edge coefficients at the resonance agree. -/
theorem transverse_triangle_reciprocal_profiles_of_powerSeries_coefficients {K : Type*}
    [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) (C : K)
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i)
    (hXGap : ∀ i j, 0 < j → j < n → coeff K j (x i) = 0)
    (hYGap : ∀ i j, 0 < j → j < n → coeff K j (y i) = 0) :
    let ρ := constantCoeff K
    let β (i : Fin 3) := ρ (u i : K⟦X⟧)
    let z (i : Fin 3) := (β i)⁻¹
    let v (i : Fin 3) := (↑(u i)⁻¹ : K⟦X⟧) ^ 3
    let force (w : Fin 3 → K) (i : Fin 3) :=
      -2 * z i ^ 3 * w i + z (i + 1) ^ 3 * w (i + 1) + z (i + 2) ^ 3 * w (i + 2)
    (∑ i, z i) = 0 →
    (∀ i, C * coeff K n (x i) = -force (ρ ∘ x) i) →
    (∀ i, 3 * C * coeff K n (y i) = force (ρ ∘ y) i) →
    (∀ i, coeff K n (v i * x i) = coeff K n (v 0 * x 0)) →
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    q = 0 ∨ q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
  intro ρ β z v force hPot hX hY hCoeff q s
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hProduct (i : Fin 3) : β i ^ 2 = ρ (x i) * ρ (y i) := by
    simpa only [map_pow, map_mul] using congrArg ρ (hSq i)
  have hSumX : (∑ i, (ρ ∘ x) i) = 0 := by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hCenterX
  have hSumY : (∑ i, (ρ ∘ y) i) = 0 := by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hCenterY
  have hReciprocalProduct (i : Fin 3) : (z i)⁻¹ ^ 2 = (ρ ∘ x) i * (ρ ∘ y) i := by
    change ((β i)⁻¹)⁻¹ ^ 2 = _
    rw [inv_inv]
    exact hProduct i
  exact transverse_triangle_reciprocal_profiles_of_force_resonance z (ρ ∘ x) (ρ ∘ y)
    (fun i => inv_ne_zero (hβ i)) hPot hSumX hSumY hReciprocalProduct
    (transverse_triangle_resonant_corrections_eq_of_powerSeries_coefficients n hn C u x y hSq
      hXGap hYGap hX hY hCoeff)

end

end SaariVerification
