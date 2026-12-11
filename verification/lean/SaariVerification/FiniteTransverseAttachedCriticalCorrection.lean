import SaariVerification.PowerSeriesFirstInverseCube

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- With one factor fixed through the first positive degree, its
constant coefficient determines the first reciprocal correction. -/
theorem powerSeries_reciprocal_first_correction_of_product {K : Type*}
    [Field K] [CharZero K] (m : ℕ) (hm : 0 < m) (u : K⟦X⟧ˣ)
    (x y : K⟦X⟧) (hSq : (u : K⟦X⟧) ^ 2 = x * y)
    (hX : ∀ j, 0 < j → j < m → coeff K j x = 0)
    (hY : ∀ j, 0 < j → j < m → coeff K j y = 0)
    (hXm : coeff K m x = 0) :
    coeff K m (↑u⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * ((constantCoeff K (u : K⟦X⟧))⁻¹ ^ 3) *
        (constantCoeff K x * coeff K m y) := by
  obtain ⟨hGap, hLead⟩ := powerSeries_mul_first_positive_coeff x y m hm hX hY
  have hS : ∀ j, 0 < j → j < m → coeff K j ((u : K⟦X⟧) ^ 2) = 0 := by rwa [hSq]
  rw [(powerSeries_reciprocal_first_positive_coeff_of_square u m hm hS).2,
    hSq, hLead, coeff_zero_eq_constantCoeff_apply, hXm, zero_mul, add_zero]

private theorem inverse_cube_times_square {K : Type*} [Field K] (b : K) (hb : b ≠ 0) :
    b ^ 2 * b⁻¹ ^ 3 = b⁻¹ := by
  field_simp [hb]
  ring

set_option maxHeartbeats 5200000 in
/-- The critical correction for a uniform triangle and weaker
attachment violates regular potential. -/
theorem finite_transverse_attached_uniform_correction_false {K : Type*}
    [Field K] [CharZero K]
    (m : ℕ) (hm : 0 < m) (C : K) (hC : C ≠ 0) (u : Fin 4 → K⟦X⟧ˣ)
    (x y : Fin 3 → K⟦X⟧) (w d : K)
    (hSq : ∀ i : Fin 3, (u i.castSucc : K⟦X⟧) ^ 2 = x i * y i)
    (hX : ∀ i j, 0 < j → j < m → coeff K j (x i) = 0)
    (hY : ∀ i j, 0 < j → j < m → coeff K j (y i) = 0)
    (hXm : ∀ i, coeff K m (x i) = 0) (hOpp : coeff K m (y 2) = 0) :
    let ρ := constantCoeff K
    let β (i : Fin 4) := ρ (u i : K⟦X⟧)
    let κ (i : Fin 4) := (β i)⁻¹ ^ 3
    β 3 ^ 2 = w * d →
    -4 * C * d = -(ρ (x 0) * κ 0 + ρ (x 1) * κ 1) →
    5 * C * coeff K m (y 0) = -w * κ 3 →
    5 * C * coeff K m (y 1) = -w * κ 3 →
    (∑ i : Fin 3, coeff K m (↑(u i.castSucc)⁻¹ : K⟦X⟧)) + (β 3)⁻¹ = 0 →
    False := by
  intro ρ β κ hAtt hPlus h₀ h₁ hPot
  have hβ : β 3 ≠ 0 := ((u 3).map ρ.toMonoidHom).ne_zero
  have hRecip (i : Fin 3) : coeff K m (↑(u i.castSucc)⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * κ i.castSucc * (ρ (x i) * coeff K m (y i)) :=
    powerSeries_reciprocal_first_correction_of_product m hm (u i.castSucc) (x i) (y i)
      (hSq i) (hX i) (hY i) (hXm i)
  have hR₀ : coeff K m (↑(u 0)⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * κ 0 * (ρ (x 0) * coeff K m (y 0)) := hRecip 0
  have hR₁ : coeff K m (↑(u 1)⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * κ 1 * (ρ (x 1) * coeff K m (y 1)) := hRecip 1
  have hR₂ : coeff K m (↑(u 2)⁻¹ : K⟦X⟧) = 0 := by
    have h := hRecip 2
    rw [hOpp, mul_zero, mul_zero] at h
    exact h
  have hInv : β 3 ^ 2 * κ 3 = (β 3)⁻¹ := inverse_cube_times_square _ hβ
  have hSum : 5 * C *
      (coeff K m (↑(u 0)⁻¹ : K⟦X⟧) + coeff K m (↑(u 1)⁻¹ : K⟦X⟧)) =
      2 * C * (β 3)⁻¹ := by
    rw [hR₀, hR₁, ← hInv, hAtt]
    linear_combination -(1 / 2 : K) * κ 0 * ρ (x 0) * h₀ -
      (1 / 2 : K) * κ 1 * ρ (x 1) * h₁ + (1 / 2 : K) * w * κ 3 * hPlus
  have hPot' : coeff K m (↑(u 0)⁻¹ : K⟦X⟧) + coeff K m (↑(u 1)⁻¹ : K⟦X⟧) +
      (β 3)⁻¹ = 0 := by
    rw [Fin.sum_univ_three] at hPot
    change coeff K m (↑(u 0)⁻¹ : K⟦X⟧) + coeff K m (↑(u 1)⁻¹ : K⟦X⟧) +
      coeff K m (↑(u 2)⁻¹ : K⟦X⟧) + (β 3)⁻¹ = 0 at hPot
    simpa only [hR₂, add_zero] using hPot
  have hBad : 7 * C * (β 3)⁻¹ = 0 := by linear_combination 5 * C * hPot' - hSum
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hC) (inv_ne_zero hβ)) hBad

set_option maxHeartbeats 5600000 in
/-- When the opposite edge and attachment are maximal, the critical
potential correction would make the smaller triangle squares equal. -/
theorem finite_transverse_attached_opposite_correction_false {K : Type*}
    [Field K] [CharZero K]
    (m : ℕ) (hm : 0 < m) (C : K) (hC : C ≠ 0) (u : Fin 4 → K⟦X⟧ˣ)
    (x y : Fin 2 → K⟦X⟧) (p q b : K) (hDistinct : p ≠ q)
    (hSq : ∀ i : Fin 2, (u (Fin.natAdd 2 i) : K⟦X⟧) ^ 2 = x i * y i)
    (hX : ∀ i j, 0 < j → j < m → coeff K j (x i) = 0)
    (hY : ∀ i j, 0 < j → j < m → coeff K j (y i) = 0)
    (hXm : ∀ i, coeff K m (x i) = 0) (hOpp : coeff K m (y 0) = 0) :
    let ρ := constantCoeff K
    let β (i : Fin 4) := ρ (u i : K⟦X⟧)
    let κ (i : Fin 4) := (β i)⁻¹ ^ 3
    β 0 ^ 2 = p * b → β 1 ^ 2 = q * b →
    -4 * C * b = -ρ (x 1) * κ 3 →
    5 * C * coeff K m (y 1) = -(p * κ 0 + q * κ 1) →
    coeff K m (↑(u 2)⁻¹ : K⟦X⟧) + coeff K m (↑(u 3)⁻¹ : K⟦X⟧) +
      ((β 0)⁻¹ + (β 1)⁻¹) = 0 →
    False := by
  intro ρ β κ hB₀ hB₁ hSmall hPlus hPot
  have hβ (i : Fin 4) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hR₂ : coeff K m (↑(u 2)⁻¹ : K⟦X⟧) = 0 := by
    rw [powerSeries_reciprocal_first_correction_of_product m hm (u 2) (x 0) (y 0)
      (hSq 0) (hX 0) (hY 0) (hXm 0), hOpp, mul_zero, mul_zero]
  have hR₃ : coeff K m (↑(u 3)⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * κ 3 * (ρ (x 1) * coeff K m (y 1)) :=
    powerSeries_reciprocal_first_correction_of_product m hm (u 3) (x 1) (y 1)
      (hSq 1) (hX 1) (hY 1) (hXm 1)
  have hInv (i : Fin 4) : β i ^ 2 * κ i = (β i)⁻¹ := inverse_cube_times_square _ (hβ i)
  have hSum : 5 * C * coeff K m (↑(u 3)⁻¹ : K⟦X⟧) =
      2 * C * ((β 0)⁻¹ + (β 1)⁻¹) := by
    rw [hR₃, ← hInv 0, ← hInv 1, hB₀, hB₁]
    linear_combination -(1 / 2 : K) * κ 3 * ρ (x 1) * hPlus +
      (1 / 2 : K) * (p * κ 0 + q * κ 1) * hSmall
  have hBad : 7 * C * ((β 0)⁻¹ + (β 1)⁻¹) = 0 := by
    rw [hR₂, zero_add] at hPot
    linear_combination 5 * C * hPot - hSum
  have hCancel : (β 0)⁻¹ + (β 1)⁻¹ = 0 :=
    (mul_eq_zero.mp hBad).resolve_left (mul_ne_zero (by norm_num) hC)
  have hOpposite : β 1 = -β 0 := by
    apply inv_injective
    rw [inv_neg]
    exact eq_neg_of_add_eq_zero_right hCancel
  have hb : b ≠ 0 := right_ne_zero_of_mul (hB₀ ▸ pow_ne_zero 2 (hβ 0))
  rw [hOpposite, neg_sq] at hB₁
  exact hDistinct (mul_right_cancel₀ hb (hB₀.symm.trans hB₁))

end

end SaariVerification
