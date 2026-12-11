import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

/-- At the critical path orders, regular potential requires the first
reciprocal corrections of the two ends to cancel the leading middle term. -/
theorem finite_transverse_path_critical_potential_coeff {K : Type*}
    [Field K] (m : ℕ) (hm : 0 < m) (u : Fin 3 → K⟦X⟧ˣ) :
    let A := K⟦X⟧
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let n : Fin 3 → ℕ := ![2 * m, m, 2 * m]
    let r (i : Fin 3) := z ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    PowerSeries.coeff K m (↑(u 0)⁻¹ : A) + (PowerSeries.constantCoeff K (u 1 : A))⁻¹ +
      PowerSeries.coeff K m (↑(u 2)⁻¹ : A) = 0 := by
  intro A z f n r hPot
  let L := K⸨X⸩
  let t : L := HahnSeries.single 1 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hTerm (i : Fin 3) : f (↑(u i)⁻¹ : A) = t ^ n i * (f (r i))⁻¹ := by
    rw [show r i = z ^ n i * (u i : A) from rfl, map_mul f, map_pow f, hz, map_units_inv f,
      mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero (n i) ht), mul_one]
  obtain ⟨P, hP⟩ := hPot
  have h := hP
  rw [Fin.sum_univ_three] at h
  have hSum : (↑(u 0)⁻¹ : A) + z ^ m * (↑(u 1)⁻¹ : A) + (↑(u 2)⁻¹ : A) = z ^ (2 * m) * P := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change f _ = f _
    rw [map_mul f (z ^ (2 * m)) P, map_pow f z (2 * m), hz, h,
      map_add f, map_add f, map_mul f (z ^ m) (↑(u 1)⁻¹ : A), map_pow f z m, hz,
      hTerm 0, hTerm 1, hTerm 2]
    change t ^ (2 * m) * (f (r 0))⁻¹ + t ^ m * (t ^ m * (f (r 1))⁻¹) +
      t ^ (2 * m) * (f (r 2))⁻¹ =
        t ^ (2 * m) * ((f (r 0))⁻¹ + (f (r 1))⁻¹ + (f (r 2))⁻¹)
    rw [← mul_assoc (t ^ m), ← pow_add, ← two_mul]
    ring
  have hCoeff := congrArg (PowerSeries.coeff K m) hSum
  rw [map_add, map_add] at hCoeff
  have hMiddle : PowerSeries.coeff K m (z ^ m * (↑(u 1)⁻¹ : A)) =
      (PowerSeries.constantCoeff K (u 1 : A))⁻¹ := by
    simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_units_inv] using
      PowerSeries.coeff_X_pow_mul (↑(u 1)⁻¹ : A) m 0
  have hReg : PowerSeries.coeff K m (z ^ (2 * m) * P) = 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries]
    exact (laurent_coeffs_of_monomial_mul_powerSeries (2 * m) P).1 _ (by omega)
  rwa [hMiddle, hReg] at hCoeff

end

end SaariVerification
