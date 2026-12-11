import SaariVerification.PowerSeriesLocalCoefficients

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- The coefficient of a product computed from its two coefficient functions. -/
def powerSeriesConvolutionCoeff {K : Type*} [Semiring K] (x y : ℕ → K) (j : ℕ) : K :=
  ∑ i ∈ Finset.range (j + 1), x i * y (j - i)

/-- Power-series multiplication has the finite coefficient convolution. -/
theorem powerSeries_coeff_eq_convolution {K : Type*} [CommSemiring K] (p q : K⟦X⟧) (j : ℕ) :
    coeff K j (p * q) = powerSeriesConvolutionCoeff (fun i => coeff K i p) (fun i => coeff K i q) j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Solve the next coefficient of the signed inverse square root.
The leading coefficients fix the sign, and all inverse-root entries
on the right are below `m+1` when evaluated inside the sums. -/
def inverseSquareRootNextCoeff {K : Type*} [Field K] (s r : ℕ → K) (m : ℕ) : K :=
  -(s 0 * (∑ i ∈ Finset.range m, r (i + 1) * r (m - i)) + s (m + 1) * r 0 ^ 2 +
      ∑ i ∈ Finset.range m, s (i + 1) * powerSeriesConvolutionCoeff r r (m - i)) /
    (2 * s 0 * r 0)

/-- A unit signed length supplies the chosen signed square-root inverse
of its squared series, by an identity in the power-series ring. -/
theorem signed_unit_mul_inverse_square {K : Type*} [Field K]
    (u : K⟦X⟧ˣ) (s : K⟦X⟧) (h : (u : K⟦X⟧) ^ 2 = s) : s * (↑u⁻¹ : K⟦X⟧) ^ 2 = 1 := by
  rw [← h, ← mul_pow, Units.mul_inv, one_pow]

/-- The finite inverse squared-distance recurrence gives the exact next
coefficient of the signed reciprocal length. -/
theorem powerSeries_inverse_square_root_coeff {K : Type*} [Field K] [CharZero K]
    (s r : K⟦X⟧) (h : s * r ^ 2 = 1) (m : ℕ) :
    coeff K (m + 1) r = inverseSquareRootNextCoeff
      (fun i => coeff K i s) (fun i => coeff K i r) m := by
  have hm := congrArg (coeff K (m + 1)) h
  have hZeroPow : coeff K 0 (r ^ 2) = (coeff K 0 r) ^ 2 := by
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow]
  rw [coeff_one, if_neg (Nat.succ_ne_zero m), powerSeries_coeff_product_endpoints,
    powerSeries_coeff_square_split, hZeroPow] at hm
  have h0 := congrArg (constantCoeff K) h
  rw [map_mul, map_pow, map_one, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply] at h0
  have hS : coeff K 0 s ≠ 0 := left_ne_zero_of_mul (h0.trans_ne one_ne_zero)
  have hR : coeff K 0 r ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide), mul_zero] at h0
    exact zero_ne_one h0
  have he (j : ℕ) : coeff K j (r ^ 2) = powerSeriesConvolutionCoeff
      (fun i => coeff K i r) (fun i => coeff K i r) j := by
    rw [pow_two, powerSeries_coeff_eq_convolution]
  simp_rw [he] at hm
  unfold inverseSquareRootNextCoeff
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hS) hR)).mpr
  linear_combination hm

end

end SaariVerification
