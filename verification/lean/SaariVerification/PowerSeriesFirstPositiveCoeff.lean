import SaariVerification.PowerSeriesLocalCoefficients

namespace SaariVerification

open scoped PowerSeries BigOperators

/-- When both series have a gap below degree `n`, only their constant
and degree-`n` coefficients contribute to degree `n` in the product. -/
theorem powerSeries_mul_first_positive_coeff {K : Type*} [Field K]
    (f g : K⟦X⟧) (n : ℕ) (hn : 0 < n)
    (hf : ∀ j, 0 < j → j < n → PowerSeries.coeff K j f = 0)
    (hg : ∀ j, 0 < j → j < n → PowerSeries.coeff K j g = 0) :
    (∀ j, 0 < j → j < n → PowerSeries.coeff K j (f * g) = 0) ∧
    PowerSeries.coeff K n (f * g) =
      PowerSeries.coeff K 0 f * PowerSeries.coeff K n g + PowerSeries.coeff K n f * PowerSeries.coeff K 0 g := by
  have hEndpoints (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
      PowerSeries.coeff K j (f * g) =
        PowerSeries.coeff K 0 f * PowerSeries.coeff K j g + PowerSeries.coeff K j f * PowerSeries.coeff K 0 g := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [powerSeries_coeff_product_endpoints]
    have hZero : (∑ i ∈ Finset.range m, PowerSeries.coeff K (i + 1) f * PowerSeries.coeff K (m - i) g) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hf (i + 1) (by omega) (by omega), zero_mul]
    rw [hZero, add_zero]
  refine ⟨fun j hj hjn => ?_, hEndpoints n hn le_rfl⟩
  rw [hEndpoints j hj hjn.le, hg j hj hjn, hf j hj hjn, mul_zero, zero_mul, zero_add]

end SaariVerification
