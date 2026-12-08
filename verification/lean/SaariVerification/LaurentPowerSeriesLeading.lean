import SaariVerification.UniformizerExpansionOrder

namespace SaariVerification

noncomputable section

open HahnSeries
open scoped LaurentSeries PowerSeries

/-- Multiplication by a Laurent monomial shifts the lowest possible
degree of a power series and preserves its constant coefficient there. -/
theorem laurent_zpow_mul_powerSeries_coeff {K : Type*} [Field K]
    (n : ℤ) (x : K⟦X⟧) :
    let t : K⸨X⸩ := single 1 1
    let f := t ^ n * (x : K⸨X⸩)
    (∀ j < n, f.coeff j = 0) ∧ f.coeff n = PowerSeries.constantCoeff K x := by
  intro t f
  have hn : t ^ n = single n 1 := (RatFunc.single_zpow n).symm
  have h (j : ℤ) : f.coeff j = (x : K⸨X⸩).coeff (j - n) := by
    change (t ^ n * (x : K⸨X⸩)).coeff j = _
    rw [hn]
    nth_rw 1 [show j = (j - n) + n by omega]
    rw [coeff_single_mul_add, one_mul]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h]
    apply coeff_eq_zero_of_lt_order
    exact (show j - n < 0 by omega).trans_le (laurent_order_nonnegative_of_powerSeries x)
  · rw [h, sub_self]
    change (x : K⸨X⸩).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The inverse cube of a signed length factored into a uniformizer
power and a unit starts at minus three times that power. -/
theorem laurent_inverse_cube_of_powerSeries_monomial_unit {K : Type*} [Field K]
    (n : ℕ) (u : K⟦X⟧ˣ) :
    let f := (↑((PowerSeries.X : K⟦X⟧) ^ n * (u : K⟦X⟧)) : K⸨X⸩)⁻¹ ^ 3
    (∀ j < -3 * (n : ℤ), f.coeff j = 0) ∧
      f.coeff (-3 * (n : ℤ)) = (PowerSeries.constantCoeff K (u : K⟦X⟧))⁻¹ ^ 3 := by
  intro f
  let t : K⸨X⸩ := single 1 1
  let x : K⟦X⟧ := (↑u⁻¹ : K⟦X⟧) ^ 3
  have hf : f = t ^ (-3 * (n : ℤ)) * (x : K⸨X⸩) := by
    let a : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K
    change (a ((PowerSeries.X : K⟦X⟧) ^ n * (u : K⟦X⟧)))⁻¹ ^ 3 =
      t ^ (-3 * (n : ℤ)) * a x
    rw [map_mul a, map_pow a (PowerSeries.X : K⟦X⟧) n, mul_inv_rev, mul_pow, mul_comm]
    have hU : (a (u : K⟦X⟧))⁻¹ = a (↑u⁻¹ : K⟦X⟧) := (map_units_inv a u).symm
    have hT : a (PowerSeries.X : K⟦X⟧) = t := PowerSeries.coe_X
    have hPole : (t ^ n)⁻¹ ^ 3 = t ^ (-3 * (n : ℤ)) := by
      calc
        _ = (t ^ (-(n : ℤ))) ^ ((3 : ℕ) : ℤ) := by simp only [zpow_natCast, zpow_neg]
        _ = _ := by rw [← zpow_mul]; congr 1; ring
    rw [hU, ← map_pow a (↑u⁻¹ : K⟦X⟧) 3, hT, hPole]
  rw [hf]
  obtain ⟨hBelow, hLead⟩ := laurent_zpow_mul_powerSeries_coeff (-3 * (n : ℤ)) x
  refine ⟨hBelow, hLead.trans ?_⟩
  change PowerSeries.constantCoeff K ((↑u⁻¹ : K⟦X⟧) ^ 3) = _
  rw [map_pow, map_units_inv]

end

end SaariVerification
