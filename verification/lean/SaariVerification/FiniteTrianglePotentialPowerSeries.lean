import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3200 in
set_option maxHeartbeats 6500000 in
/-- Multiplying by the common signed-length monomial gives a regular
power-series identity for all potential coefficients of the triangle. -/
theorem finite_triangle_potential_powerSeries {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (n : ℕ) (u e : Fin 3 → K⟦X⟧ˣ) (U : k) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let z := (PowerSeries.X : A)
    (∑ i, (f (z ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k K⸨X⸩ U →
    (∑ i, (↑(u i)⁻¹ : A)) + z ^ n * (∑ i, (↑(e i)⁻¹ : A)) = z ^ n * algebraMap k A U := by
  intro A f z hU
  let t : K⸨X⸩ := HahnSeries.single 1 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hU₁ (i : Fin 3) : f (↑(u i)⁻¹ : A) = t ^ n * (f (z ^ n * (u i : A)))⁻¹ := by
    rw [map_mul f, map_pow f, hz, map_units_inv, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero n ht), mul_one]
  have hE₁ (i : Fin 3) : f (↑(e i)⁻¹ : A) = (f (e i : A))⁻¹ := map_units_inv f (e i)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change f ((∑ i, (↑(u i)⁻¹ : A)) + z ^ n * (∑ i, (↑(e i)⁻¹ : A))) = f (z ^ n * algebraMap k A U)
  rw [map_add f, map_mul f, map_mul f, map_pow f, hz, map_sum f, map_sum f]
  simp_rw [hU₁, hE₁]
  rw [← Finset.mul_sum, ← mul_add, hU]
  rfl

set_option maxRecDepth 3200 in
set_option maxHeartbeats 8000000 in
/-- At time order two and common signed-length order one, every strictly
positive Laurent potential coefficient is a sum of two ordinary coefficients. -/
theorem finite_triangle_potential_positive_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (u e : Fin 3 → K⟦X⟧ˣ) (U : k) (j : ℕ) (hj : 0 < j) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let z := (PowerSeries.X : A)
    (∑ i, (f (z * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k K⸨X⸩ U →
    (∑ i, coeff K (j + 1) (↑(u i)⁻¹ : A)) + (∑ i, coeff K j (↑(e i)⁻¹ : A)) = 0 := by
  intro A f z hU
  have h := finite_triangle_potential_powerSeries 1 u e U (by simpa only [pow_one] using hU)
  have hCoeff := congrArg (coeff K (j + 1)) h
  change coeff K (j + 1)
    ((∑ i, (↑(u i)⁻¹ : A)) + (PowerSeries.X : A) ^ (1 : ℕ) * (∑ i, (↑(e i)⁻¹ : A))) =
    coeff K (j + 1) ((PowerSeries.X : A) ^ (1 : ℕ) * algebraMap k A U) at hCoeff
  rw [map_add, coeff_X_pow_mul, coeff_X_pow_mul, map_sum, map_sum, PowerSeries.algebraMap_apply,
    coeff_C, if_neg hj.ne'] at hCoeff
  exact hCoeff

end

end SaariVerification
