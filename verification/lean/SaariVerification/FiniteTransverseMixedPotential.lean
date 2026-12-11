import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

/-- For two vanishing orders in a two-to-one ratio, the first
reciprocal corrections of maximal lengths cancel the smaller poles. -/
theorem finite_transverse_mixed_order_potential_coeff {K ι : Type*}
    [Field K] [Fintype ι]
    (m : ℕ) (hm : 0 < m) (n : ι → ℕ) (u : ι → K⟦X⟧ˣ)
    (hOrders : ∀ i, n i = 2 * m ∨ n i = m) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let r (i : ι) := PowerSeries.X ^ n i * (u i : A)
    (∑ i, (f (r i))⁻¹) ∈ f.range →
    (∑ i, if n i = 2 * m then PowerSeries.coeff K m (↑(u i)⁻¹ : A)
      else (PowerSeries.constantCoeff K (u i : A))⁻¹) = 0 := by
  intro A f r hPot
  let z : A := PowerSeries.X
  let t : K⸨X⸩ := HahnSeries.single 1 1
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hLead (i : ι) : f (↑(u i)⁻¹ : A) = t ^ n i * (f (r i))⁻¹ := by
    rw [show r i = z ^ n i * (u i : A) from rfl, map_mul f, map_pow f, hz, map_units_inv f,
      mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero (n i) ht), mul_one]
  let v (i : ι) : A := if n i = 2 * m then ↑(u i)⁻¹ else z ^ m * ↑(u i)⁻¹
  have hScale (i : ι) : f (v i) = t ^ (2 * m) * (f (r i))⁻¹ := by
    rcases hOrders i with h | h
    · rw [show v i = (↑(u i)⁻¹ : A) from if_pos h, hLead, h]
    · have hne : n i ≠ 2 * m := by omega
      rw [show v i = z ^ m * (↑(u i)⁻¹ : A) from if_neg hne, map_mul f, map_pow f, hz,
        hLead, h, ← mul_assoc, ← pow_add, ← two_mul]
  obtain ⟨P, hP⟩ := hPot
  have hSum : (∑ i, v i) = z ^ (2 * m) * P := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change f _ = f _
    rw [map_sum f, map_mul f, map_pow f, hz, hP, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hScale i)
  have hCoeff (i : ι) : PowerSeries.coeff K m (v i) =
      if n i = 2 * m then PowerSeries.coeff K m (↑(u i)⁻¹ : A)
      else (PowerSeries.constantCoeff K (u i : A))⁻¹ := by
    by_cases h : n i = 2 * m
    · rw [show v i = (↑(u i)⁻¹ : A) from if_pos h, if_pos h]
    · rw [show v i = z ^ m * (↑(u i)⁻¹ : A) from if_neg h, if_neg h]
      simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_units_inv] using
        PowerSeries.coeff_X_pow_mul (↑(u i)⁻¹ : A) m 0
  have hReg : PowerSeries.coeff K m (z ^ (2 * m) * P) = 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries]
    exact (laurent_coeffs_of_monomial_mul_powerSeries (2 * m) P).1 _ (by omega)
  have h := congrArg (PowerSeries.coeff K m) hSum
  rwa [map_sum, hReg, Finset.sum_congr rfl (fun i _ => hCoeff i)] at h

end

end SaariVerification
