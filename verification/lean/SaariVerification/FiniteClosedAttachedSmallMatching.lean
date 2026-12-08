import SaariVerification.FiniteClosedAttachedSmallCoefficient
import SaariVerification.FiniteClosedAttachedSmallForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4200 in
set_option maxHeartbeats 14500000 in
/-- The next attachment force is nonzero. Matching its exponent to
the acceleration fixes the ratio of signed-length orders. -/
theorem closed_attached_small_order_matching
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (s d : ℤ) (hd : 0 < d) (hds : d < s) (hsd : s < 2 * d) (hds' : 3 * d < 2 * s)
    (a : K) (ha : a ≠ 0) (X Y : Fin 3 → K⸨X⸩) (r : Fin 4 → K⸨X⸩)
    (x y : Fin 3 → K) (β : Fin 4 → K) (hβ₀ : β 0 ≠ 0) (hβ₁ : β 1 ≠ 0) (hβ₃ : β 3 ≠ 0)
    (hYneq : y 0 ≠ y 1) (hX₂ : LaurentTermAt (X 2) (2 * d) (x 2))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2)) (hx₂ : x 2 ≠ 0) (hy₂ : y 2 ≠ 0)
    (hr₀ : LaurentTermAt (r 0) s (β 0)) (hr₁ : LaurentTermAt (r 1) s (β 1))
    (hr₃ : LaurentTermAt (r 3) d (β 3))
    (hY₀ : LaurentTermAt (Y 0) (2 * s) (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * s) (y 1))
    (hSq₀ : X 0 * Y 0 = r 0 ^ 2) (hSq₁ : X 1 * Y 1 = r 1 ^ 2)
    (hs₀ : x 0 * y 0 = β 0 ^ 2) (hs₁ : x 1 * y 1 = β 1 ^ 2)
    (hCancel : x 0 * (β 0)⁻¹ ^ 3 + x 1 * (β 1)⁻¹ ^ 3 = 0)
    (E : K⸨X⸩) (hE : LaurentTermAt E 0 (E.coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let N := 2 * s
    let h := N - 3 * d
    let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let γ := -(y 2 * (β 3)⁻¹ ^ 3) / A (N + h)
    let C := x 0 ^ 2 * (β 0)⁻¹ ^ 5 + x 1 ^ 2 * (β 1)⁻¹ ^ 5
    (∀ i : Fin 2, LaurentTermAt (X i.castSucc - HahnSeries.single 0 (x i.castSucc)) s
      ((X i.castSucc - HahnSeries.single 0 (x i.castSucc)).coeff s)) →
    (∀ i : Fin 2, LaurentTermAt (Y i.castSucc - HahnSeries.single N (y i.castSucc)) (N + h) γ) →
    D (D (X 2)) = -(X 0 * (r 0)⁻¹ ^ 3) - X 1 * (r 1)⁻¹ ^ 3 - 2 * (X 2 * (r 3)⁻¹ ^ 3) + E →
    5 * d = 3 * s ∧ A (2 * d) * x 2 = (3 / 2 : K) * γ * C ∧
      A (N + h) * γ = -(y 2 * (β 3)⁻¹ ^ 3) := by
  intro t N h A D γ C hX' hY' hForce
  have hh : 0 < h := by dsimp only [h, N]; omega
  have hhs : h < s := by dsimp only [h, N]; omega
  have hAN (j : ℤ) (hj : j ≠ 0) (hjN : j ≠ N) : A j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hj))
      (sub_ne_zero.mpr (Int.cast_injective.ne hjN))
  have hA₀ := hAN (N + h) (by dsimp only [N, h] at *; omega) (by omega)
  have hγ : γ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hy₂ (pow_ne_zero _ (inv_ne_zero hβ₃)))) hA₀
  have hC : C ≠ 0 := closed_attached_small_second_weight_ne_zero _ _ _ _ _ _ hβ₀ hβ₁ hs₀ hs₁ hYneq hCancel
  have hT₀ := (closed_attached_small_force_correction s h hh hhs _ _ _ _ _ _ γ
    hβ₀ hSq₀ hs₀ hY₀ hr₀ (hX' 0) (hY' 0)).2
  have hT₁ := (closed_attached_small_force_correction s h hh hhs _ _ _ _ _ _ γ
    hβ₁ hSq₁ hs₁ hY₁ hr₁ (hX' 1) (hY' 1)).2
  have hSingle : (HahnSeries.single (-3 * s) (x 0 * (β 0)⁻¹ ^ 3) : K⸨X⸩) +
      HahnSeries.single (-3 * s) (x 1 * (β 1)⁻¹ ^ 3) = 0 := by
    let f : K →+ K⸨X⸩ := HahnSeries.single.addMonoidHom (-3 * s)
    change f _ + f _ = 0
    rw [← map_add f, hCancel, map_zero]
  have hInner : LaurentTermAt (X 0 * (r 0)⁻¹ ^ 3 + X 1 * (r 1)⁻¹ ^ 3) (-3 * s + h)
      (-(3 / 2 : K) * γ * C) := by
    have ht := hT₀.add hT₁
    have he : X 0 * (r 0)⁻¹ ^ 3 - HahnSeries.single (-3 * s) (x 0 * (β 0)⁻¹ ^ 3) +
        (X 1 * (r 1)⁻¹ ^ 3 - HahnSeries.single (-3 * s) (x 1 * (β 1)⁻¹ ^ 3)) =
        X 0 * (r 0)⁻¹ ^ 3 + X 1 * (r 1)⁻¹ ^ 3 := by
      calc
        _ = X 0 * (r 0)⁻¹ ^ 3 + X 1 * (r 1)⁻¹ ^ 3 -
            (HahnSeries.single (-3 * s) (x 0 * (β 0)⁻¹ ^ 3) +
              HahnSeries.single (-3 * s) (x 1 * (β 1)⁻¹ ^ 3)) := by abel
        _ = _ := by rw [hSingle, sub_zero]
    rw [he] at ht
    convert ht using 1
    dsimp only [C]
    ring
  have hAtt : LaurentTermAt (X 2 * (r 3)⁻¹ ^ 3) (-d) (x 2 * (β 3)⁻¹ ^ 3) := by
    convert hX₂.mul (hr₃.inv hβ₃).cube using 1
    omega
  have hFT : LaurentTermAt (D (D (X 2))) (-3 * s + h) ((3 / 2 : K) * γ * C) := by
    rw [hForce, show -(X 0 * (r 0)⁻¹ ^ 3) - X 1 * (r 1)⁻¹ ^ 3 =
      -(X 0 * (r 0)⁻¹ ^ 3 + X 1 * (r 1)⁻¹ ^ 3) by ring, sub_eq_add_neg]
    have ht := ((hInner.neg.add (hAtt.neg_two_mul.earlier (by omega))).add (hE.earlier (by omega)))
    convert ht using 1 <;> ring
  have hDX := hX₂.monomial_time_acceleration (k := k) N a
  change LaurentTermAt (D (D (X 2))) (2 * d - 2 * N) (A (2 * d) * x 2) at hDX
  have hNZ := mul_ne_zero (hAN (2 * d) (by omega) (by dsimp only [N]; omega)) hx₂
  have hNZ' : (3 / 2 : K) * γ * C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hγ) hC
  obtain ⟨hExponent, hCoeff⟩ := hDX.compare hFT hNZ hNZ'
  refine ⟨by dsimp only [h, N] at hExponent; omega, hCoeff, ?_⟩
  dsimp only [γ]
  field_simp [hA₀] <;> ring

end

end SaariVerification
