import SaariVerification.InfinityPairedStarGauge

namespace SaariVerification

open scoped LaurentSeries

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

/-- With a regular Euler factor, a regular coordinate has no terms
between its constant term and the first nonzero exponent of its
second derivative. -/
theorem regular_series_coefficients_of_acceleration
    (c u : K⸨X⸩) (a b v : K) (m : ℤ) (hm : 0 < m) (ha : a ≠ 0)
    (hc : LaurentTermAt c 0 a) (hu : LaurentTermAt u 0 b) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    LaurentTermAt (D (D u)) m v →
      LaurentTermAt (u - HahnSeries.C b) m (v / ((m : K) * a) ^ 2) := by
  intro D hForce
  let w := u - HahnSeries.C b
  have hw : LaurentTermAt w 0 0 := by
    simpa only [w, HahnSeries.C_apply, sub_self] using hu.sub (LaurentTermAt.const b)
  have hz : D (HahnSeries.C b) = 0 := by
    rw [show D (HahnSeries.C b) = c *
        laurentEulerWithCoefficients (0 : Derivation k K K) (HahnSeries.C b) from rfl]
    suffices h : laurentEulerWithCoefficients (0 : Derivation k K K) (HahnSeries.C b) = 0 by
      rw [h, mul_zero]
    apply HahnSeries.ext
    funext l
    by_cases hl : l = 0 <;>
      simp [laurentEulerWithCoefficients_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, hl]
  have hD : D (D w) = D (D u) := by rw [show D w = D u by
    dsimp only [w]; rw [map_sub, hz, sub_zero]]
  have hTerm : LaurentTermAt w m (w.coeff m) := by
    apply LaurentTermAt.of_coeffs
    intro l hl
    by_contra hn
    have hNZ : w ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
    let j := w.order
    have hj : 0 < j := hw.strict_of_zero hNZ
    have hjl : j ≤ l := le_of_not_gt (fun h => hn (HahnSeries.coeff_eq_zero_of_lt_order h))
    have hd := ((LaurentTermAt.of_series w).derivative_over (k := k) hc).derivative_over (k := k) hc
    simp only [add_zero] at hd
    rw [hD] at hd
    have he := hd.coeff.symm.trans (hForce.earlier (show j < m by omega)).coeff
    exact mul_ne_zero ha (mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hj))
      (mul_ne_zero ha (mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hj))
        (HahnSeries.leadingCoeff_ne_iff.mpr hNZ)))) he
  have h := (hTerm.derivative_over (k := k) hc).derivative_over (k := k) hc
  simp only [add_zero] at h
  rw [hD] at h
  have hCoeff := h.coeff.symm.trans hForce.coeff
  refine ⟨hTerm.lower, (eq_div_iff (pow_ne_zero 2 (mul_ne_zero
    (Int.cast_ne_zero.mpr (ne_of_gt hm)) ha))).mpr ?_⟩
  linear_combination hCoeff

/-- After the leading coefficient cancels, a mode of negative Euler
exponent cannot acquire another negative term below a higher force
threshold if its acceleration multiplier remains fixed. -/
theorem euler_mode_subleading_bound
    (c u : K⸨X⸩) (a : K) (p q : ℤ) (hq : q ≤ 0) (ha : a ≠ 0)
    (hc : LaurentTermAt c 0 a) (hu : LaurentTermAt u p 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let A := D (D u) - HahnSeries.C (((p : K) * a) ^ 2) * u
    LaurentTermAt A q (A.coeff q) → LaurentTermAt u q (u.coeff q) := by
  intro D A hForce
  apply LaurentTermAt.of_coeffs
  intro l hl
  by_contra hn
  have hNZ : u ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  let j := u.order
  have hpj : p < j := hu.strict_of_zero hNZ
  have hjl : j ≤ l := le_of_not_gt (fun h => hn (HahnSeries.coeff_eq_zero_of_lt_order h))
  have hDj := ((LaurentTermAt.of_series u).derivative_over (k := k) hc).derivative_over (k := k) hc
  have hProd := (LaurentTermAt.const (((p : K) * a) ^ 2)).mul (LaurentTermAt.of_series u)
  simp only [add_zero, zero_add] at hDj hProd
  have hLeft := hDj.sub hProd
  change LaurentTermAt A j _ at hLeft
  have he := hLeft.coeff.symm.trans (hForce.earlier (show j < q by omega)).coeff
  have hz : (((j - p : ℤ) : K) * ((j + p : ℤ) : K) * a ^ 2) * u.leadingCoeff = 0 := by
    push_cast
    linear_combination he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 ha))
    (HahnSeries.leadingCoeff_ne_iff.mpr hNZ) hz

end SaariVerification
