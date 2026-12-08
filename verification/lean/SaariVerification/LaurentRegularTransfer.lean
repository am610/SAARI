import SaariVerification.UniformizerExpansionOrder
import SaariVerification.LaurentCoefficientMap

namespace SaariVerification

open scoped LaurentSeries PowerSeries

/-- Laurent series of nonnegative order are exactly the power series. -/
theorem laurent_order_nonnegative_iff_range {K : Type*} [Field K] (x : K⸨X⸩) :
    0 ≤ x.order ↔ x ∈ (algebraMap K⟦X⟧ K⸨X⸩).range := by
  constructor
  · intro hx
    refine ⟨PowerSeries.X ^ x.order.toNat * x.powerSeriesPart, ?_⟩
    exact LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg hx)
  · rintro ⟨p, rfl⟩
    exact laurent_order_nonnegative_of_powerSeries p

/-- An injective extension of Laurent coefficients preserves and
reflects regularity in the corresponding power series ring. -/
theorem laurentSeriesMap_regular_iff {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (x : K⸨X⸩) :
    laurentSeriesMap f x ∈ (algebraMap L⟦X⟧ L⸨X⸩).range ↔
      x ∈ (algebraMap K⟦X⟧ K⸨X⸩).range := by
  rw [← laurent_order_nonnegative_iff_range, order_laurentSeriesMap f f.injective,
    laurent_order_nonnegative_iff_range]

end SaariVerification
