import SaariVerification.MonomialTimeScaledAcceleration
import SaariVerification.PowerSeriesCompress

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

private def laurentDilationIndex (n : ℕ) : ℤ →+ ℤ where
  toFun j := (n : ℤ) * j
  map_zero' := mul_zero _
  map_add' := mul_add _

private theorem laurentDilationIndex_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (laurentDilationIndex n) := by
  intro i j hij
  change (n : ℤ) * i = (n : ℤ) * j at hij
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne') hij

private theorem laurentDilationIndex_le_iff (n : ℕ) (hn : 0 < n) (i j : ℤ) :
    laurentDilationIndex n i ≤ laurentDilationIndex n j ↔ i ≤ j := by
  change (n : ℤ) * i ≤ (n : ℤ) * j ↔ i ≤ j
  exact mul_le_mul_left (by exact_mod_cast hn)

/-- Substitute the monomial of degree `n` in a Laurent series. -/
def laurentDilation {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) : K⸨X⸩ →+* K⸨X⸩ :=
  HahnSeries.embDomainRingHom (laurentDilationIndex n) (laurentDilationIndex_injective n hn)
    (laurentDilationIndex_le_iff n hn)

/-- At a multiple of the dilation degree, the source coefficient is unchanged. -/
theorem laurentDilation_coeff {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) (x : K⸨X⸩) (j : ℤ) :
    (laurentDilation n hn x).coeff ((n : ℤ) * j) = x.coeff j :=
  HahnSeries.embDomain_coeff

/-- The Laurent dilation has zero coefficients outside its exponent image. -/
theorem laurentDilation_coeff_eq_zero {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (x : K⸨X⸩) (j : ℤ) (h : ¬ (n : ℤ) ∣ j) :
    (laurentDilation n hn x).coeff j = 0 := by
  apply HahnSeries.embDomain_notin_range
  rintro ⟨i, hi⟩
  exact h ⟨i, hi.symm⟩

/-- Laurent dilation is injective, so it reflects the Newtonian equations. -/
theorem laurentDilation_injective {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) :
    Function.Injective (laurentDilation (K := K) n hn) :=
  HahnSeries.embDomain_injective

/-- A Laurent monomial acquires its dilated degree. -/
theorem laurentDilation_single {K : Type*} [Field K] (n : ℕ) (hn : 0 < n) (j : ℤ) (c : K) :
    laurentDilation n hn (HahnSeries.single j c) = HahnSeries.single ((n : ℤ) * j) c :=
  HahnSeries.embDomain_single

set_option maxRecDepth 2600 in
/-- Dilation cancels compression on the power series supported at multiples. -/
theorem laurentDilation_of_powerSeriesCompress {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (x : supportedPowerSeries K n) :
    laurentDilation n hn ((powerSeriesCompress n hn x : K⟦X⟧) : K⸨X⸩) = (x.1 : K⸨X⸩) := by
  ext j
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  by_cases h : (n : ℤ) ∣ j
  · obtain ⟨i, rfl⟩ := h
    rw [laurentDilation_coeff]
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      rw [← Int.natCast_mul, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
        coeff_powerSeriesCompress]
    · rw [HahnSeries.coeff_eq_zero_of_lt_order ((lt_of_not_ge hi).trans_le
        (laurent_order_nonnegative_of_powerSeries (powerSeriesCompress n hn x)))]
      exact (HahnSeries.coeff_eq_zero_of_lt_order ((mul_neg_of_pos_of_neg hn' (lt_of_not_ge hi)).trans_le
        (laurent_order_nonnegative_of_powerSeries x.1))).symm
  · rw [laurentDilation_coeff_eq_zero n hn _ j h]
    by_cases hj : 0 ≤ j
    · lift j to ℕ using hj
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact (mem_supportedPowerSeries_iff.mp x.2 j (fun hd => h (Int.natCast_dvd_natCast.mpr hd))).symm
    · exact (HahnSeries.coeff_eq_zero_of_lt_order ((lt_of_not_ge hj).trans_le
        (laurent_order_nonnegative_of_powerSeries x.1))).symm

set_option maxRecDepth 3200 in
set_option maxHeartbeats 8500000 in
/-- Compressing a monomial time parameter conjugates the physical-time
derivative, with the Euler multiplier scaled by the dilation degree. -/
theorem laurentDilation_monomial_time_derivation {k K : Type*}
    [Field k] [Field K] [Algebra k K] (n : ℕ) (hn : 0 < n) (N : ℤ) (a : K) (x : K⸨X⸩) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C (a * (n : K))) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-((n : ℤ) * N)) * HahnSeries.C a) (0 : Derivation k K K)
    laurentDilation n hn (D x) = E (laurentDilation n hn x) := by
  intro t D E
  ext j
  by_cases h : (n : ℤ) ∣ j
  · obtain ⟨i, rfl⟩ := h
    rw [laurentDilation_coeff]
    have hd : (D x).coeff ((i + N) - N) = (a * (n : K)) * ((i + N : ℤ) : K) * x.coeff (i + N) :=
      monomial_time_laurent_velocity_coeff (k := k) N (a * (n : K)) x (i + N)
    have he : (E (laurentDilation n hn x)).coeff ((n : ℤ) * (i + N) - (n : ℤ) * N) =
        a * (((n : ℤ) * (i + N) : ℤ) : K) * (laurentDilation n hn x).coeff ((n : ℤ) * (i + N)) :=
      monomial_time_laurent_velocity_coeff (k := k) ((n : ℤ) * N) a _ ((n : ℤ) * (i + N))
    rw [add_sub_cancel_right] at hd
    have hShift : (n : ℤ) * (i + N) - (n : ℤ) * N = (n : ℤ) * i := by ring
    rw [hShift, laurentDilation_coeff, Int.cast_mul, Int.cast_natCast] at he
    rw [hd, he]
    ring
  · rw [laurentDilation_coeff_eq_zero n hn _ j h]
    have hj : ¬ (n : ℤ) ∣ j + (n : ℤ) * N := fun hj =>
      h ((dvd_add_left (dvd_mul_right (n : ℤ) N)).mp hj)
    have he : (E (laurentDilation n hn x)).coeff (j + (n : ℤ) * N - (n : ℤ) * N) =
        a * ((j + (n : ℤ) * N : ℤ) : K) * (laurentDilation n hn x).coeff (j + (n : ℤ) * N) :=
      monomial_time_laurent_velocity_coeff (k := k) ((n : ℤ) * N) a _ (j + (n : ℤ) * N)
    rw [add_sub_cancel_right, laurentDilation_coeff_eq_zero n hn _ _ hj, mul_zero] at he
    exact he.symm

end

end SaariVerification
