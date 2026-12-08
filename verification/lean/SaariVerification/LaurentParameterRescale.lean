import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open PowerSeries Finset
open scoped LaurentSeries PowerSeries BigOperators

private def laurentRescaleSeries {K : Type*} [Field K] (c : Kˣ) (x : K⸨X⸩) : K⸨X⸩ where
  coeff j := (c : K) ^ j * x.coeff j
  isPWO_support' := x.isPWO_support.mono (fun j hj => by
    change (c : K) ^ j * x.coeff j ≠ 0 at hj
    exact (HahnSeries.mem_support x j).mpr (right_ne_zero_of_mul hj))

private theorem laurentRescaleSeries_support {K : Type*} [Field K] (c : Kˣ) (x : K⸨X⸩) :
    (laurentRescaleSeries c x).support = x.support := by
  ext j
  have hNZ : (c : K) ^ j ≠ 0 := zpow_ne_zero j c.ne_zero
  simp only [HahnSeries.mem_support, laurentRescaleSeries, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨hNZ, h⟩⟩

/-- Substitution of a nonzero constant times the formal parameter in
a Laurent series, including at negative exponents. -/
def laurentParameterRescale {K : Type*} [Field K] (c : Kˣ) : K⸨X⸩ →+* K⸨X⸩ where
  toFun := laurentRescaleSeries c
  map_zero' := by
    ext j
    change (c : K) ^ j * (0 : K⸨X⸩).coeff j = (0 : K⸨X⸩).coeff j
    rw [HahnSeries.coeff_zero, mul_zero]
  map_one' := by
    ext j
    change (c : K) ^ j * (HahnSeries.single (0 : ℤ) (1 : K)).coeff j = _
    rcases eq_or_ne j 0 with rfl | hj
    · rw [zpow_zero, one_mul]; rfl
    · rw [HahnSeries.coeff_single_of_ne hj, mul_zero]
      exact (HahnSeries.coeff_single_of_ne hj).symm
  map_add' x y := by
    ext j
    change (c : K) ^ j * (x + y).coeff j = _
    simp only [HahnSeries.coeff_add, laurentRescaleSeries, mul_add]
  map_mul' x y := by
    ext j
    change (c : K) ^ j * (x * y).coeff j = (laurentRescaleSeries c x * laurentRescaleSeries c y).coeff j
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    have hSupport : addAntidiagonal (laurentRescaleSeries c x).isPWO_support
        (laurentRescaleSeries c y).isPWO_support j = addAntidiagonal x.isPWO_support y.isPWO_support j := by
      ext p
      simp only [mem_addAntidiagonal, laurentRescaleSeries_support]
    rw [hSupport]
    apply Finset.sum_congr rfl
    intro p hp
    have hExp := (mem_addAntidiagonal.mp hp).2.2
    change (c : K) ^ j * (x.coeff p.1 * y.coeff p.2) =
      ((c : K) ^ p.1 * x.coeff p.1) * ((c : K) ^ p.2 * y.coeff p.2)
    rw [← hExp, zpow_add₀ c.ne_zero]
    ring

/-- Rescaling a Laurent series multiplies its coefficient by the corresponding signed power. -/
theorem laurentParameterRescale_coeff {K : Type*} [Field K] (c : Kˣ) (x : K⸨X⸩) (j : ℤ) :
    (laurentParameterRescale c x).coeff j = (c : K) ^ j * x.coeff j := rfl

/-- Rescaling Laurent series commutes with the usual nonnegative power-series rescaling. -/
theorem laurentParameterRescale_powerSeries {K : Type*} [Field K] (c : Kˣ) (p : K⟦X⟧) :
    laurentParameterRescale c (p : K⸨X⸩) = (rescale (c : K) p : K⸨X⸩) := by
  ext j
  rw [laurentParameterRescale_coeff]
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, coeff_rescale, zpow_natCast]
  · rw [HahnSeries.coeff_eq_zero_of_lt_order ((lt_of_not_ge hj).trans_le
        (laurent_order_nonnegative_of_powerSeries p)), mul_zero]
    exact (HahnSeries.coeff_eq_zero_of_lt_order ((lt_of_not_ge hj).trans_le
      (laurent_order_nonnegative_of_powerSeries (rescale (c : K) p)))).symm

/-- Constants are fixed by parameter rescaling. -/
theorem laurentParameterRescale_constant {K : Type*} [Field K] (c : Kˣ) (a : K) :
    laurentParameterRescale c (HahnSeries.C a) = HahnSeries.C a := by
  ext j
  rw [laurentParameterRescale_coeff, HahnSeries.C_apply]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [zpow_zero, one_mul]
  · rw [HahnSeries.coeff_single_of_ne hj, mul_zero]

set_option maxRecDepth 3100 in
set_option maxHeartbeats 6500000 in
/-- Rescaling the monomial time parameter multiplies its Euler
coefficient by the inverse power dictated by the time order. -/
theorem laurentParameterRescale_monomial_time_derivation {k K : Type*}
    [Field k] [Field K] [Algebra k K] (c : Kˣ) (N : ℤ) (a : K) (x : K⸨X⸩) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-N) * HahnSeries.C (a * (c : K) ^ (-N))) (0 : Derivation k K K)
    laurentParameterRescale c (D x) = E (laurentParameterRescale c x) := by
  intro t D E
  ext j
  have hd : (D x).coeff ((j + N) - N) = a * ((j + N : ℤ) : K) * x.coeff (j + N) :=
    monomial_time_laurent_velocity_coeff (k := k) N a x (j + N)
  have he : (E (laurentParameterRescale c x)).coeff ((j + N) - N) =
      (a * (c : K) ^ (-N)) * ((j + N : ℤ) : K) * (laurentParameterRescale c x).coeff (j + N) :=
    monomial_time_laurent_velocity_coeff (k := k) N (a * (c : K) ^ (-N)) _ (j + N)
  rw [add_sub_cancel_right] at hd he
  rw [laurentParameterRescale_coeff, hd, he, laurentParameterRescale_coeff]
  have hPow := zpow_add₀ c.ne_zero (-N) (j + N)
  rw [show -N + (j + N) = j by omega] at hPow
  rw [hPow]
  ring

end

end SaariVerification
