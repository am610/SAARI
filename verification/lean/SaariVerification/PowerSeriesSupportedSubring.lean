import SaariVerification.PowerSeriesModularSupport

namespace SaariVerification

open PowerSeries
open scoped PowerSeries

/-- Through degree `j`, only multiples of `n` can carry coefficients. -/
def supportedPowerSeriesThrough (K : Type*) [Field K] (n j : ℕ) : Subring K⟦X⟧ where
  carrier := {f | ∀ i ≤ j, ¬ n ∣ i → coeff K i f = 0}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := by
    intro i _ hi
    have h0 : i ≠ 0 := fun he => hi (he.symm ▸ dvd_zero n)
    rw [coeff_one, if_neg h0]
  add_mem' := by
    intro f g hf hg i hi hni
    rw [map_add, hf i hi hni, hg i hi hni, add_zero]
  neg_mem' := by
    intro f hf i hi hni
    rw [map_neg, hf i hi hni, neg_zero]
  mul_mem' := by
    intro f g hf hg i hi hni
    exact powerSeries_coeff_mul_eq_zero_of_nonmultiple n i hni f g
      (fun q hq => hf q (hq.trans hi)) (fun q hq => hg q (hq.trans hi))

/-- The support condition weakens as the degree bound decreases. -/
theorem supportedPowerSeriesThrough_mono {K : Type*} [Field K] {n i j : ℕ} (h : i ≤ j) :
    supportedPowerSeriesThrough K n j ≤ supportedPowerSeriesThrough K n i :=
  fun _ hf _ hq => hf _ (hq.trans h)

/-- Constant series belong to the degree-bounded subring. -/
theorem powerSeries_constant_mem_supportedThrough {K : Type*} [Field K]
    (n j : ℕ) (c : K) : C K c ∈ supportedPowerSeriesThrough K n j := by
  intro i _ hi
  have h0 : i ≠ 0 := fun he => hi (he.symm ▸ dvd_zero n)
  rw [coeff_C, if_neg h0]

/-- A monomial shift through a multiple preserves membership. -/
theorem powerSeries_monomial_mul_mem_supportedThrough {K : Type*} [Field K]
    {n j d : ℕ} (h : n ∣ d) {f : K⟦X⟧} (hf : f ∈ supportedPowerSeriesThrough K n j) :
    (PowerSeries.X : K⟦X⟧) ^ d * f ∈ supportedPowerSeriesThrough K n j := by
  intro i hi hni
  exact powerSeries_coeff_monomial_shift_eq_zero_of_nonmultiple n d i h hni f
    (supportedPowerSeriesThrough_mono hi hf)

/-- Lower-degree support and vanishing of the current nonmultiple
coefficient combine into degree-bounded support. -/
theorem powerSeries_mem_supportedThrough_of_coeff {K : Type*} [Field K]
    {n j : ℕ} {f : K⟦X⟧} (h : ∀ i < j, ¬ n ∣ i → coeff K i f = 0)
    (hj : ¬ n ∣ j → coeff K j f = 0) : f ∈ supportedPowerSeriesThrough K n j := by
  intro i hi hni
  rcases hi.lt_or_eq with hlt | rfl
  · exact h i hlt hni
  · exact hj hni

/-- Support of a square propagates to the signed unit root and its
reciprocal, given the support of both below the current degree. -/
theorem powerSeries_unit_mem_supportedThrough_of_square {K : Type*}
    [Field K] [CharZero K] {n j : ℕ} (u : K⟦X⟧ˣ)
    (hU : ∀ i < j, ¬ n ∣ i → coeff K i (u : K⟦X⟧) = 0)
    (hInv : ∀ i < j, ¬ n ∣ i → coeff K i (↑u⁻¹ : K⟦X⟧) = 0)
    (hSq : (u : K⟦X⟧) ^ 2 ∈ supportedPowerSeriesThrough K n j) :
    (u : K⟦X⟧) ∈ supportedPowerSeriesThrough K n j ∧
    (↑u⁻¹ : K⟦X⟧) ∈ supportedPowerSeriesThrough K n j := by
  have hRoot : (u : K⟦X⟧) ∈ supportedPowerSeriesThrough K n j :=
    powerSeries_mem_supportedThrough_of_coeff hU (fun hj =>
      powerSeries_unit_square_coeff_zero_of_nonmultiple n j hj u hU (hSq j le_rfl hj))
  exact ⟨hRoot, powerSeries_mem_supportedThrough_of_coeff hInv (fun hj =>
      powerSeries_unit_inv_coeff_zero_of_nonmultiple n j hj u hRoot hInv)⟩

end SaariVerification
