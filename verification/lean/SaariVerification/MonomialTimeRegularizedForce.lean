import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

/-- The rescaled force determines a power-series coefficient at the
first possible degree and kills earlier nonresonant coefficients. -/
theorem monomial_time_regularized_force_coefficients {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b j : ℕ) (a : K) (ha : a ≠ 0) (x F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ b * D (D (f x)) →
    (0 < j → j ≠ N → j + b < 2 * N → PowerSeries.coeff K j x = 0) ∧
    (j + b = 2 * N → a ^ 2 * (j : K) * ((j : K) - (N : K)) * PowerSeries.coeff K j x =
      PowerSeries.constantCoeff K F) := by
  intro f t D hF
  obtain ⟨hBefore, hBoundary⟩ := monomial_time_scaled_acceleration_coeff (k := k)
    N b (j : ℤ) a x F hF
  constructor
  · intro hj hN hBound
    have h := hBefore (by exact_mod_cast hBound)
    simp only [Int.cast_natCast, LaurentSeries.coeff_coe_powerSeries] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 ha) (Nat.cast_ne_zero.mpr hj.ne'))
      (sub_ne_zero.mpr (Nat.cast_injective.ne hN)))
  · intro h
    simpa only [Int.cast_natCast, LaurentSeries.coeff_coe_powerSeries] using
      hBoundary (by exact_mod_cast h)

end

end SaariVerification
