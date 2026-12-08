import SaariVerification.PowerSeriesFirstInverseCube

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 5100000 in
/-- At the critical alternating-path orders the first divided-square
corrections give a reciprocal sum incompatible with constant potential. -/
theorem finite_transverse_path_critical_correction_false {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (hm : 0 < m) (C : K) (hC : C ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i)
    (hXGap : ∀ i, i ≠ 1 → ∀ j, 0 < j → j < m → coeff K j (x i) = 0)
    (hYGap : ∀ i, i ≠ 1 → ∀ j, 0 < j → j < m → coeff K j (y i) = 0) :
    let ρ := constantCoeff K
    let β (i : Fin 3) := ρ (u i : K⟦X⟧)
    let κ (i : Fin 3) := (β i)⁻¹ ^ 3
    (β 2 = -β 0) →
    coeff K m (x 0) = 0 → coeff K m (x 2) = 0 →
    5 * C * coeff K m (y 0) = -ρ (x 1) * κ 1 →
    5 * C * coeff K m (y 2) = ρ (x 1) * κ 1 →
    -4 * C * ρ (y 1) = -(ρ (x 0) + ρ (x 2)) * κ 0 →
    coeff K m (↑(u 0)⁻¹ : K⟦X⟧) + (β 1)⁻¹ + coeff K m (↑(u 2)⁻¹ : K⟦X⟧) = 0 →
    False := by
  intro ρ β κ hOpp hX₀ hX₂ hY₀ hY₂ hMid hPot
  have hBeta : β 1 ≠ 0 := ((u 1).map ρ.toMonoidHom).ne_zero
  have hCube : κ 2 = -κ 0 := by
    change (β 2)⁻¹ ^ 3 = -(β 0)⁻¹ ^ 3
    rw [hOpp, inv_neg]
    ring
  have hRecip (i : Fin 3) (hi : i ≠ 1) (hx : coeff K m (x i) = 0) :
      coeff K m (↑(u i)⁻¹ : K⟦X⟧) = -(1 / 2 : K) * κ i * (ρ (x i) * coeff K m (y i)) := by
    obtain ⟨hGap, hN⟩ := powerSeries_mul_first_positive_coeff (x i) (y i) m hm (hXGap i hi) (hYGap i hi)
    have hGap' : ∀ j, 0 < j → j < m → coeff K j ((u i : K⟦X⟧) ^ 2) = 0 := by
      simpa only [hSq i] using hGap
    rw [(powerSeries_reciprocal_first_positive_coeff_of_square (u i) m hm hGap').2,
      hSq i, hN, coeff_zero_eq_constantCoeff_apply, hx, zero_mul, add_zero]
  have hMidSq : ρ (x 1) * ρ (y 1) = β 1 ^ 2 := by
    simpa only [map_pow, map_mul] using (congrArg ρ (hSq 1)).symm
  have hInv : β 1 ^ 2 * κ 1 = (β 1)⁻¹ := by
    change β 1 ^ 2 * (β 1)⁻¹ ^ 3 = (β 1)⁻¹
    field_simp [hBeta]
    ring
  have hSum : 5 * C *
      (coeff K m (↑(u 0)⁻¹ : K⟦X⟧) + coeff K m (↑(u 2)⁻¹ : K⟦X⟧)) =
        2 * C * (β 1)⁻¹ := by
    rw [hRecip 0 (by decide) hX₀, hRecip 2 (by decide) hX₂, hCube, ← hInv, ← hMidSq]
    linear_combination -(1 / 2 : K) * κ 0 * ρ (x 0) * hY₀ +
      (1 / 2 : K) * κ 0 * ρ (x 2) * hY₂ + (1 / 2 : K) * ρ (x 1) * κ 1 * hMid
  have hBad : 7 * C * (β 1)⁻¹ = 0 := by linear_combination 5 * C * hPot - hSum
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hC) (inv_ne_zero hBeta)) hBad

end

end SaariVerification
