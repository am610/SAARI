import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

/-- With a monomial time factor, each Laurent velocity coefficient is
obtained from just one position coefficient. -/
theorem monomial_time_laurent_velocity_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] (N : ℤ) (a : K) (x : K⸨X⸩) (j : ℤ) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    (D x).coeff (j - N) = a * (j : K) * x.coeff j := by
  intro t D
  have ht : t ^ (-N) = HahnSeries.single (-N) 1 := (RatFunc.single_zpow (-N)).symm
  have hF : t ^ (-N) * HahnSeries.C a = HahnSeries.single (-N) a := by
    rw [ht, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
  change ((t ^ (-N) * HahnSeries.C a) * laurentEulerWithCoefficients (0 : Derivation k K K) x).coeff (j - N) = _
  rw [hF, sub_eq_add_neg, HahnSeries.coeff_single_mul_add, laurentEulerWithCoefficients_coeff,
    Derivation.zero_apply, add_zero, mul_assoc]

/-- The exact second derivative in a monomial time parameter vanishes
at the constant and physical-time exponents. -/
theorem monomial_time_laurent_acceleration_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K] (N : ℤ) (a : K) (x : K⸨X⸩) (j : ℤ) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    (D (D x)).coeff (j - 2 * N) = a ^ 2 * (j : K) * ((j : K) - (N : K)) * x.coeff j := by
  intro t D
  have h₁ := monomial_time_laurent_velocity_coeff (k := k) N a x j
  have h₂ := monomial_time_laurent_velocity_coeff (k := k) N a (D x) (j - N)
  change (D x).coeff (j - N) = _ at h₁
  change (D (D x)).coeff ((j - N) - N) = _ at h₂
  rw [show j - 2 * N = (j - N) - N by omega, h₂, h₁, Int.cast_sub]
  ring

end

end SaariVerification
