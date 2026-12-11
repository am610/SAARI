import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

/-- A factored position cannot vanish beyond the first degree
determined by a nonzero rescaled acceleration residue. -/
theorem monomial_time_factored_position_order_le {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (N b d : ℕ) (a : K) (u F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ b * D (D (f (PowerSeries.X ^ d * u))) →
    PowerSeries.constantCoeff K F ≠ 0 → d + b ≤ 2 * N := by
  intro f t D hF hRes
  apply le_of_not_gt
  intro h
  let j := 2 * (N : ℤ) - (b : ℤ)
  have hAt := (monomial_time_scaled_acceleration_coeff (k := k) N b j a
    (PowerSeries.X ^ d * u) F hF).2 (by dsimp only [j]; ring)
  have hz := (laurent_coeffs_of_monomial_mul_powerSeries d u).1 j (by dsimp only [j]; omega)
  rw [hz, mul_zero] at hAt
  exact hRes hAt.symm

/-- A nonzero leading position coefficient before the first force
degree must be linear in physical time. -/
theorem monomial_time_factored_position_resonance {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b d : ℕ) (hd : 0 < d) (a : K) (ha : a ≠ 0) (u F : K⟦X⟧)
    (hu : PowerSeries.constantCoeff K u ≠ 0) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ b * D (D (f (PowerSeries.X ^ d * u))) →
    d + b < 2 * N → d = N := by
  intro f t D hF h
  have hAt := (monomial_time_scaled_acceleration_coeff (k := k) N b (d : ℤ) a
    (PowerSeries.X ^ d * u) F hF).1 (by exact_mod_cast h)
  rw [(laurent_coeffs_of_monomial_mul_powerSeries d u).2, Int.cast_natCast] at hAt
  have hZero : (d : K) - (N : K) = 0 :=
    ((mul_eq_zero.mp hAt).resolve_right hu |> mul_eq_zero.mp).resolve_left
      (mul_ne_zero (pow_ne_zero 2 ha) (Nat.cast_ne_zero.mpr hd.ne'))
  exact Nat.cast_injective (sub_eq_zero.mp hZero)

end

end SaariVerification
