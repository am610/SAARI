import SaariVerification.FiniteClosedAttachedSmallForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 6300000 in
private theorem closed_attached_small_square_defect_coeff (s j : ℤ) (hjs : j < s)
    (X Y r : K⸨X⸩) (x y β c : K) (hSq : X * Y = r ^ 2) (hLead : x * y = β ^ 2)
    (hY : LaurentTermAt Y (2 * s) y) (hX : LaurentTermAt (X - HahnSeries.single 0 x) s c) :
    let g := HahnSeries.single s β
    let dY := Y - HahnSeries.single (2 * s) y
    (r ^ 2 - g ^ 2).coeff (2 * s + j) = x * dY.coeff (2 * s + j) := by
  intro g dY
  let m : K⸨X⸩ := HahnSeries.single 0 x
  have hEq : r ^ 2 - g ^ 2 = (X - m) * Y + m * dY := by
    have hm : g ^ 2 = m * HahnSeries.single (2 * s) y := by
      rw [pow_two]
      dsimp only [g, m]
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, two_mul, ← pow_two, hLead]
    rw [← hSq, hm]
    dsimp only [dY]
    ring
  rw [hEq, HahnSeries.coeff_add, ((hX.mul hY).earlier (show 2 * s + j < s + 2 * s by omega)).coeff, zero_add]
  exact HahnSeries.coeff_single_zero_mul

set_option maxRecDepth 4400 in
set_option maxHeartbeats 15500000 in
/-- The common second correction cancels from the three inner
reciprocals. Their first quadratic correction survives at the
leading degree of the attachment reciprocal. -/
theorem closed_attached_small_potential_sum (s d : ℤ) (hd : 0 < d) (hds : d < s) (hOrder : 5 * d = 3 * s)
    (X Y r : Fin 4 → K⸨X⸩) (x y β c : Fin 4 → K) (γ : K)
    (hβ : ∀ i, β i ≠ 0)
    (hR : ∀ i : Fin 3, LaurentTermAt (r i.castSucc) s (β i.castSucc))
    (hR₃ : LaurentTermAt (r 3) d (β 3))
    (hY : ∀ i : Fin 3, LaurentTermAt (Y i.castSucc) (2 * s) (y i.castSucc))
    (hX : ∀ i : Fin 3, LaurentTermAt (X i.castSucc - HahnSeries.single 0 (x i.castSucc)) s (c i.castSucc))
    (hSq : ∀ i : Fin 3, X i.castSucc * Y i.castSucc = r i.castSucc ^ 2)
    (hLead : ∀ i : Fin 3, x i.castSucc * y i.castSucc = β i.castSucc ^ 2)
    (hCancel : x 0 * (β 0)⁻¹ ^ 3 + x 1 * (β 1)⁻¹ ^ 3 = 0) :
    let h := 2 * s - 3 * d
    let dY (i : Fin 4) := Y i - HahnSeries.single (2 * s) (y i)
    let C := x 0 ^ 2 * (β 0)⁻¹ ^ 5 + x 1 ^ 2 * (β 1)⁻¹ ^ 5
    LaurentTermAt (dY 0) (2 * s + h) γ → LaurentTermAt (dY 1) (2 * s + h) γ →
    LaurentTermAt (dY 2) (3 * s) ((dY 2).coeff (3 * s)) → dY 1 - dY 0 = dY 2 →
    ((r 0)⁻¹ + (r 1)⁻¹ + (r 2)⁻¹ + (r 3)⁻¹).coeff (-d) = (β 3)⁻¹ + (3 / 8 : K) * γ ^ 2 * C := by
  intro h dY C hY₀ hY₁ hY₂ hD
  have hh : 0 < h := by dsimp only [h]; omega
  have hhs : h < s := by dsimp only [h]; omega
  have hhh : 2 * h < s := by dsimp only [h]; omega
  have hDeg : -s + 2 * h = -d := by dsimp only [h]; omega
  let j := 2 * s + 2 * h
  let δ := (dY 0).coeff j
  have hj : j < 3 * s := by dsimp only [j]; omega
  have hδ₂ : (dY 2).coeff j = 0 := (hY₂.earlier hj).coeff
  have hδ₁ : (dY 1).coeff j = δ := by
    apply sub_eq_zero.mp
    rw [← HahnSeries.coeff_sub, hD, hδ₂]
  have hFix (i : Fin 3) (g : K) (hG : LaurentTermAt (dY i.castSucc) (2 * s + h) g) :
      ((r i.castSucc)⁻¹).coeff (-d) = -(1 / 2 : K) * (β i.castSucc)⁻¹ ^ 3 *
        (x i.castSucc * (dY i.castSucc).coeff j) +
        (3 / 8 : K) * (β i.castSucc)⁻¹ ^ 5 * (x i.castSucc * g) ^ 2 := by
    have hx : LaurentTermAt (X i.castSucc - HahnSeries.single 0 (x i.castSucc)) s
        ((X i.castSucc - HahnSeries.single 0 (x i.castSucc)).coeff s) := ⟨(hX i).lower, rfl⟩
    have hGap := (closed_attached_small_force_correction s h hh hhs _ _ _ _ _ _ g
      (hβ _) (hSq i) (hLead i) (hY i) (hR i) hx hG).1
    have hT := laurent_signed_reciprocal_second_coeff s h hh _ _ (hβ _) _ (hR i) hGap
    have hC := closed_attached_small_square_defect_coeff s (2 * h) hhh _ _ _ _ _ _ _
      (hSq i) (hLead i) (hY i) (hX i)
    rwa [hDeg, hC] at hT
  have hP₀ := hFix 0 γ hY₀
  have hP₁ := hFix 1 γ hY₁
  have hP₂ := hFix 2 0 (hY₂.earlier (by omega))
  change ((r 0)⁻¹).coeff (-d) = -(1 / 2 : K) * (β 0)⁻¹ ^ 3 * (x 0 * δ) +
    (3 / 8 : K) * (β 0)⁻¹ ^ 5 * (x 0 * γ) ^ 2 at hP₀
  change ((r 1)⁻¹).coeff (-d) = -(1 / 2 : K) * (β 1)⁻¹ ^ 3 * (x 1 * (dY 1).coeff j) +
    (3 / 8 : K) * (β 1)⁻¹ ^ 5 * (x 1 * γ) ^ 2 at hP₁
  change ((r 2)⁻¹).coeff (-d) = -(1 / 2 : K) * (β 2)⁻¹ ^ 3 * (x 2 * (dY 2).coeff j) +
    (3 / 8 : K) * (β 2)⁻¹ ^ 5 * (x 2 * 0) ^ 2 at hP₂
  rw [hδ₁] at hP₁
  rw [hδ₂] at hP₂
  have hP₃ := (hR₃.inv (hβ 3)).coeff
  simp only [HahnSeries.coeff_add, hP₀, hP₁, hP₂, hP₃]
  dsimp only [C]
  change _ = (β 3)⁻¹ + (3 / 8 : K) * γ ^ 2 * _
  linear_combination -(1 / 2 : K) * δ * hCancel

end

end SaariVerification
