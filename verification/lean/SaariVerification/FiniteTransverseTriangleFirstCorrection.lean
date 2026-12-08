import SaariVerification.MonomialTimeLaurent

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxHeartbeats 2600000 in
/-- Below the first singular triangle force, the nonresonant position
coefficients vanish. At the first force the two circular columns have
the expected acceleration multipliers with opposite signs. -/
theorem finite_transverse_triangle_first_correction {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℤ) (hn : 0 < n) (a : K) (ha : a ≠ 0) (x y : K⸨X⸩) (fx fy : K) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * n)) * HahnSeries.C a) (0 : Derivation k K K)
    let Y := t ^ (2 * n) * y
    (∀ j < -3 * n, (D (D x)).coeff j = 0) →
    (∀ j < -n, (D (D Y)).coeff j = 0) →
    (D (D x)).coeff (-3 * n) = fx → (D (D Y)).coeff (-n) = fy →
    (∀ j, 0 < j → j < n → x.coeff j = 0 ∧ y.coeff j = 0) ∧
    a ^ 2 * (n : K) ^ 2 * x.coeff n = -fx ∧
    3 * a ^ 2 * (n : K) ^ 2 * y.coeff n = fy := by
  intro t D Y hX hY hXLead hYLead
  have hShift (j : ℤ) : Y.coeff (j + 2 * n) = y.coeff j := by
    change (t ^ (2 * n) * y).coeff (j + 2 * n) = _
    rw [← RatFunc.single_zpow (2 * n), HahnSeries.coeff_single_mul_add, one_mul]
  have hAccel (f : K⸨X⸩) (j : ℤ) : (D (D f)).coeff (j - 2 * (2 * n)) =
      a ^ 2 * (j : K) * ((j : K) - ((2 * n : ℤ) : K)) * f.coeff j :=
    monomial_time_laurent_acceleration_coeff (k := k) (2 * n) a f j
  have hVanish (f : K⸨X⸩) (j : ℤ) (hj : j ≠ 0) (hRes : j ≠ 2 * n)
      (h : (D (D f)).coeff (j - 2 * (2 * n)) = 0) : f.coeff j = 0 := by
    rw [hAccel f j] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha)
      (Int.cast_ne_zero.mpr hj)) (sub_ne_zero.mpr (fun he => hRes (Int.cast_injective he))))
  refine ⟨fun j hj hjn => ?_, ?_, ?_⟩
  · refine ⟨hVanish x j hj.ne' (by omega) (hX _ (by omega)), ?_⟩
    rw [← hShift j]
    exact hVanish Y (j + 2 * n) (by omega) (by omega) (hY _ (by omega))
  · have h := hAccel x n
    rw [show n - 2 * (2 * n) = -3 * n by omega, hXLead, Int.cast_mul, Int.cast_ofNat] at h
    linear_combination h
  · have h := hAccel Y (n + 2 * n)
    rw [show n + 2 * n - 2 * (2 * n) = -n by omega, hYLead, hShift n,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h
    linear_combination -h

end

end SaariVerification
