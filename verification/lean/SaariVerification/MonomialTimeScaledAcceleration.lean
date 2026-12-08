import SaariVerification.MonomialTimeLaurent
import SaariVerification.UniformizerExpansionOrder

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

/-- Multiplying a regular series by a monomial shifts its Laurent coefficients. -/
theorem laurent_coeff_of_monomial_mul_powerSeries {K : Type*} [Field K]
    (d : ℕ) (j : ℤ) (v : K⟦X⟧) :
    (((PowerSeries.X ^ d * v : K⟦X⟧) : K⸨X⸩)).coeff (j + (d : ℤ)) = (v : K⸨X⸩).coeff j := by
  let f := HahnSeries.ofPowerSeries ℤ K
  let t : K⸨X⸩ := HahnSeries.single 1 1
  change (f (PowerSeries.X ^ d * v)).coeff (j + (d : ℤ)) = (f v).coeff j
  rw [map_mul f, map_pow f, show f PowerSeries.X = t from PowerSeries.coe_X,
    ← zpow_natCast, ← RatFunc.single_zpow (d : ℤ), HahnSeries.coeff_single_mul_add, one_mul]

/-- The first coefficient after the monomial shift is the original
constant coefficient, and all earlier coefficients vanish. -/
theorem laurent_coeffs_of_monomial_mul_powerSeries {K : Type*} [Field K]
    (d : ℕ) (v : K⟦X⟧) :
    (∀ j < (d : ℤ), (((PowerSeries.X ^ d * v : K⟦X⟧) : K⸨X⸩)).coeff j = 0) ∧
      (((PowerSeries.X ^ d * v : K⟦X⟧) : K⸨X⸩)).coeff (d : ℤ) = PowerSeries.constantCoeff K v := by
  constructor
  · intro j hj
    have h := laurent_coeff_of_monomial_mul_powerSeries d (j - (d : ℤ)) v
    rw [sub_add_cancel] at h
    exact h.trans (HahnSeries.coeff_eq_zero_of_lt_order
      ((show j - (d : ℤ) < 0 by omega).trans_le (laurent_order_nonnegative_of_powerSeries v)))
  · simpa only [zero_add, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (laurent_coeff_of_monomial_mul_powerSeries d 0 v).trans
        ((LaurentSeries.coeff_coe_powerSeries v 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply v))

/-- If a rescaled acceleration is a power series, positions below its
first possible degree have zero acceleration multiplier. At that
degree the acceleration coefficient is the residue of the rescaled force. -/
theorem monomial_time_scaled_acceleration_coeff {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (N s : ℕ) (p : ℤ) (a : K) (x F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let L := a ^ 2 * (p : K) * ((p : K) - (N : K)) * (f x).coeff p
    f F = t ^ s * D (D (f x)) →
    (p + s < 2 * (N : ℤ) → L = 0) ∧
      (p + s = 2 * (N : ℤ) → L = PowerSeries.constantCoeff K F) := by
  intro f t D L hF
  let j := p - 2 * (N : ℤ)
  have hCoeff : (D (D (f x))).coeff j = L := by
    simpa only [j, L, Int.cast_natCast] using
      monomial_time_laurent_acceleration_coeff (k := k) (N : ℤ) a (f x) p
  have hShift : (f F).coeff (j + (s : ℤ)) = L := by
    rw [hF, ← zpow_natCast, ← RatFunc.single_zpow (s : ℤ), HahnSeries.coeff_single_mul_add,
      one_mul, hCoeff]
  constructor
  · intro h
    have hj : j + (s : ℤ) < 0 := by dsimp only [j]; omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order
      (hj.trans_le (laurent_order_nonnegative_of_powerSeries F))] at hShift
    exact hShift.symm
  · intro h
    have hj : j + (s : ℤ) = 0 := by dsimp only [j]; omega
    rw [hj] at hShift
    exact hShift.symm.trans ((LaurentSeries.coeff_coe_powerSeries F 0).trans
      (PowerSeries.coeff_zero_eq_constantCoeff_apply F))

/-- A nonzero regularized force residue occurs strictly above the
acceleration bound of a regular position. -/
theorem monomial_time_scaled_acceleration_order_lt {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (N s : ℕ) (a : K) (x F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = t ^ s * D (D (f x)) → PowerSeries.constantCoeff K F ≠ 0 → s < 2 * N := by
  intro f t D hF hNZ
  apply lt_of_not_ge
  intro h
  let j := 2 * (N : ℤ) - (s : ℤ)
  have hAt := (monomial_time_scaled_acceleration_coeff (k := k) N s j a x F hF).2 (by dsimp only [j]; ring)
  apply hNZ
  rcases lt_or_eq_of_le (show j ≤ 0 by dsimp only [j]; omega) with hLt | hEq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (hLt.trans_le (laurent_order_nonnegative_of_powerSeries x)),
      mul_zero] at hAt
    exact hAt.symm
  · rw [hEq, Int.cast_zero, mul_zero, zero_mul, zero_mul] at hAt
    exact hAt.symm

end

end SaariVerification
