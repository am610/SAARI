import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

set_option maxRecDepth 3200 in
set_option maxHeartbeats 5500000 in
/-- The force coefficient for a factored position is read a fixed
number of degrees earlier in a monomial time coordinate. -/
theorem monomial_time_acceleration_coefficient_recurrence {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (N b d δ j : ℕ) (hδ : b + d + δ = 2 * N) (a : K) (x F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let z := (PowerSeries.X : K⟦X⟧)
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ b * D (D (f (z ^ d * x))) →
    a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - (N : K)) * coeff K j x =
      if δ ≤ j then coeff K (j - δ) F else 0 := by
  intro f t z D hF
  have hShift : (f (z ^ d * x)).coeff ((j : ℤ) + (d : ℤ)) = coeff K j x :=
    (laurent_coeff_of_monomial_mul_powerSeries d (j : ℤ) x).trans
      (LaurentSeries.coeff_coe_powerSeries x j)
  let p : ℤ := (j : ℤ) + (d : ℤ)
  have hCoeff := monomial_time_laurent_acceleration_coeff (k := k) (N : ℤ) a (f (z ^ d * x)) p
  change (D (D (f (z ^ d * x)))).coeff (p - 2 * (N : ℤ)) = _ at hCoeff
  have he : p - 2 * (N : ℤ) + (b : ℤ) = (j : ℤ) - (δ : ℤ) := by
    dsimp only [p]
    omega
  have hR : (f F).coeff ((j : ℤ) - (δ : ℤ)) =
      a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - (N : K)) * coeff K j x := by
    rw [← he, hF, ← zpow_natCast, ← RatFunc.single_zpow (b : ℤ), HahnSeries.coeff_single_mul_add,
      one_mul, hCoeff]
    dsimp only [p]
    rw [hShift]
    simp only [Int.cast_add, Int.cast_natCast]
  rw [← hR]
  split_ifs with h
  · rw [← Int.ofNat_sub h]
    exact LaurentSeries.coeff_coe_powerSeries F (j - δ)
  · exact HahnSeries.coeff_eq_zero_of_lt_order
      ((show (j : ℤ) - (δ : ℤ) < 0 by omega).trans_le (laurent_order_nonnegative_of_powerSeries F))

set_option maxRecDepth 3200 in
set_option maxHeartbeats 5500000 in
/-- If earlier forcing degrees are supported on multiples of `n`,
so is the present position degree away from the resonances. -/
theorem monomial_time_acceleration_coefficient_zero_of_nonmultiple {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b d δ n j : ℕ) (hδ : b + d + δ = 2 * N) (hδ₀ : 0 < δ)
    (hnδ : n ∣ δ) (hnN : n ∣ N) (hnd : n ∣ d) (hj : ¬ n ∣ j)
    (a : K) (ha : a ≠ 0) (x F : K⟦X⟧)
    (hEarlier : ∀ i < j, ¬ n ∣ i → coeff K i F = 0) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let z := (PowerSeries.X : K⟦X⟧)
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ b * D (D (f (z ^ d * x))) → coeff K j x = 0 := by
  intro f t z D hF
  have h : a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - (N : K)) * coeff K j x =
      if δ ≤ j then coeff K (j - δ) F else 0 :=
    monomial_time_acceleration_coefficient_recurrence (k := k) N b d δ j hδ a x F hF
  have hsum : ¬ n ∣ j + d := fun h => hj ((Nat.dvd_add_iff_left hnd).mpr h)
  have h0 : j + d ≠ 0 := fun h => hsum (h.symm ▸ dvd_zero n)
  have hN : j + d ≠ N := fun h => hsum (h.symm ▸ hnN)
  have hMul : a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - (N : K)) ≠ 0 := by
    rw [← Nat.cast_add]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (Nat.cast_ne_zero.mpr h0))
      (sub_ne_zero.mpr (Nat.cast_injective.ne hN))
  have hR : (if δ ≤ j then coeff K (j - δ) F else 0) = 0 := by
    split_ifs with hjδ
    · apply hEarlier _ (by omega)
      intro hb
      exact hj (Nat.sub_add_cancel hjδ ▸ dvd_add hb hnδ)
    · rfl
  exact (mul_eq_zero.mp (h.trans hR)).resolve_left hMul

end

end SaariVerification
