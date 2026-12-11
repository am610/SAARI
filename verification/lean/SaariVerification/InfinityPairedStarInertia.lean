import SaariVerification.InfinityPairedStarCoefficients

namespace SaariVerification

open scoped LaurentSeries BigOperators

set_option maxHeartbeats 3200000 in
/-- The first possible positive-order inertia coefficient compares the
three bounded lengths with the acceleration of the outer body. -/
theorem paired_star_inertia_first_coefficient
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (m : ℤ) (hm : 0 < m) (c X : K⸨X⸩) (a b I : K)
    (hc : LaurentTermAt c 0 a) (ha : a ≠ 0) (hX : LaurentTermAt X 0 b)
    (s w : Fin 3 → K⸨X⸩) (v C : Fin 3 → K) (hC : ∀ j, C j ≠ 0)
    (hs : ∀ j, LaurentTermAt (s j) m (v j))
    (hPair : ∀ j, s j + w j = HahnSeries.C (C j))
    (hInertia : (∑ j, (w j)⁻¹ ^ 2) + HahnSeries.C (4 : K) * X = HahnSeries.C I) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    LaurentTermAt (D (D X)) m ((-3 / 4 : K) * (∑ j, v j)) →
    ((m : K) * a) ^ 2 * (∑ j, (2 : K) * v j / C j ^ 3) = 3 * (∑ j, v j) := by
  intro D hForce
  have hX' := regular_series_coefficients_of_acceleration (k := k) c X a b
    ((-3 / 4 : K) * (∑ j, v j)) m hm ha hc hX hForce
  have hZero (A : K) : LaurentTermAt (HahnSeries.C A : K⸨X⸩) 0 A := LaurentTermAt.const A
  have hCoeff (A : K) : (HahnSeries.C A : K⸨X⸩).coeff m = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_gt hm)]
  have hInner (j : Fin 3) : ((w j)⁻¹ ^ 2).coeff m = 2 * v j / C j ^ 3 := by
    have h := complementary_square_first_correction m hm (v j) (C j) (hC j) (hs j) (hPair j)
    simpa only [HahnSeries.coeff_sub, hCoeff, sub_zero] using h.coeff
  have hOuter := (hZero 4).mul hX'
  rw [zero_add, mul_sub, ← map_mul] at hOuter
  have hOutCoeff : (HahnSeries.C (4 : K) * X).coeff m =
      4 * (((-3 / 4 : K) * (∑ j, v j)) / ((m : K) * a) ^ 2) := by
    simpa only [HahnSeries.coeff_sub, hCoeff, sub_zero] using hOuter.coeff
  have he := congrArg (fun x : K⸨X⸩ => x.coeff m) hInertia
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sum, hInner, hOutCoeff, hCoeff] at he
  have hx : (m : K) * a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hm)) ha
  field_simp [hx] at he
  linear_combination (1 / 4 : K) * he

/-- Equal limiting reciprocals and the triangle acceleration
multiplier force the leading exterior reciprocal coefficients to sum
to zero. -/
theorem paired_star_reciprocal_sum_zero_of_equal_weights
    {K : Type*} [Field K] [CharZero K] (m : ℤ) (a C : K) (hC : C ≠ 0) (v : Fin 3 → K)
    (hEigen : (((2 * m : ℤ) : K) * a) ^ 2 = -3 * C ^ 3)
    (hInertia : ((m : K) * a) ^ 2 * (∑ j, (2 : K) * v j / C ^ 3) = 3 * (∑ j, v j)) :
    (∑ j, v j) = 0 := by
  have he : ((m : K) * a) ^ 2 = -3 * C ^ 3 / 4 := by
    push_cast at hEigen
    linear_combination (1 / 4 : K) * hEigen
  have hSum : (∑ j, (2 : K) * v j / C ^ 3) = (2 / C ^ 3) * (∑ j, v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hFactor : (-3 * C ^ 3 / 4) * (2 / C ^ 3) = (-3 / 2 : K) := by
    field_simp [hC]
    ring
  rw [hSum, he, ← mul_assoc, hFactor] at hInertia
  have h : (-9 / 2 : K) * (∑ j, v j) = 0 := by linear_combination hInertia
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end SaariVerification
