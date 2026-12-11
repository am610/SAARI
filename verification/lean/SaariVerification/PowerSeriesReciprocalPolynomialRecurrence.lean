import SaariVerification.PowerSeriesInverseSquareRecurrence

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped BigOperators PowerSeries

/-- The signed reciprocal recurrence uses polynomial operations in the
coefficients and rational constants. The reciprocal leading coefficient
supplies the inverse of the variable part of the denominator. -/
theorem powerSeries_inverse_square_root_coeff_polynomial {K : Type*} [Field K] [CharZero K]
    (s r : K⟦X⟧) (h : s * r ^ 2 = 1) (m : ℕ) :
    let S (i : ℕ) := coeff K i s
    let R (i : ℕ) := coeff K i r
    R (m + 1) = -(1 / 2 : K) * R 0 *
      (S 0 * (∑ i ∈ Finset.range m, R (i + 1) * R (m - i)) + S (m + 1) * R 0 ^ 2 +
        ∑ i ∈ Finset.range m, S (i + 1) * powerSeriesConvolutionCoeff R R (m - i)) := by
  intro S R
  have h0 := congrArg (constantCoeff K) h
  simp only [map_mul, map_pow, map_one] at h0
  have hSR : S 0 * R 0 ^ 2 = 1 := by
    dsimp only [S, R]
    simpa only [coeff_zero_eq_constantCoeff_apply] using h0
  have hs : S 0 ≠ 0 := left_ne_zero_of_mul (hSR.trans_ne one_ne_zero)
  have hr : R 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), mul_zero] at hSR
    exact zero_ne_one hSR
  have hD : 2 * S 0 * R 0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs) hr
  have hRec : R (m + 1) = inverseSquareRootNextCoeff S R m := powerSeries_inverse_square_root_coeff s r h m
  rw [hRec, inverseSquareRootNextCoeff]
  let A := S 0 * (∑ i ∈ Finset.range m, R (i + 1) * R (m - i)) + S (m + 1) * R 0 ^ 2 +
    ∑ i ∈ Finset.range m, S (i + 1) * powerSeriesConvolutionCoeff R R (m - i)
  change -A / (2 * S 0 * R 0) = -(1 / 2 : K) * R 0 * A
  apply (div_eq_iff hD).mpr
  calc
    -A = -A * (S 0 * R 0 ^ 2) := by rw [hSR, mul_one]
    _ = (-(1 / 2 : K) * R 0 * A) * (2 * S 0 * R 0) := by ring

end

end SaariVerification
