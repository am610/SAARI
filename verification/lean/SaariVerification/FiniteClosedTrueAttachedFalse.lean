import SaariVerification.FiniteClosedTrueAttachedOrder
import SaariVerification.FiniteClosedTruePairCoefficient

namespace SaariVerification.ClosedTrueAttachedTerms

open scoped LaurentSeries BigOperators

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 15800000 in
/-- The attached triangle with a true pair contradicts the relative
orders and leading signed-square identities. -/
theorem impossible (S : ClosedTrueAttachedTerms k K) : False := by
  obtain ⟨hM, hD, hn, hMatch⟩ := S.true_edge_maximal
  obtain ⟨hTime, hbN⟩ := S.true_minus_order_eq_time
  have ha := S.a_positive
  have hb := S.b_positive
  have hs := S.s_positive
  have hOrd := S.true_orders
  have hnM := S.n_le_m
  have haN : S.a < S.N := by omega
  have hAz : S.accelCoeff S.a * S.x 0 ≠ 0 :=
    mul_ne_zero (S.accel_coeff_nonzero ha.ne' haN.ne) (S.x_nonzero 0)
  rcases hMatch with hm | hd
  · have hU := S.plus_pair_force_from_matched_edge (by omega) (by omega)
    have hUc := (S.accel_term S.X₀).compare hU hAz
      (neg_ne_zero.mpr (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1)))
    have hj : S.a = 2 * S.N - 3 * S.s := by have := hUc.1; omega
    have hBalance : 5 * S.s = 3 * S.N := by omega
    have hIndex : 2 * S.m - 2 * S.N = S.b - 3 * S.s := by omega
    have hDlt : S.b - 3 * S.s < -3 * S.d := by
      apply lt_of_not_ge
      intro hGe
      rcases lt_or_eq_of_le hGe with hLt | he
      · have hV := S.minus_neighbor_force_from_attachment hLt (by omega) (by omega)
        have h := (S.accel_term S.Y₁).index_le_of hV (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
        omega
      · have hW := S.plus_attachment_force_from_matched_edge (by omega) (by omega)
        have h := (S.accel_term S.X₂).index_le_of hW (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1))
        omega
    have hV := S.minus_neighbor_force_from_true_edge (by omega) (by omega) hDlt
    have hVnz : S.accelCoeff (2 * S.m) * S.y 1 ≠ 0 :=
      mul_ne_zero (S.accel_coeff_nonzero (by omega) (by omega)) (S.y_nonzero 1)
    have hVc := (S.accel_term S.Y₁).compare hV hVnz
      (neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 0) (S.weight_coeff_nonzero 0)))
    have hDA : S.d < S.s := by omega
    have hr₀ : LaurentTermAt (S.r 0) S.s (S.β 0) := S.length_term 0
    have hr₁ : LaurentTermAt (S.r 1) S.m (S.β 1) := S.length_term 1
    have hr₂ : LaurentTermAt (S.r 2) S.n (S.β 2) := S.length_term 2
    have hr₃ : LaurentTermAt (S.r 3) S.d (S.β 3) := S.length_term 3
    have hr₁' : LaurentTermAt (S.r 1) S.s (S.β 1) := by rwa [hm] at hr₁
    have hC : (S.β 0)⁻¹ + (S.β 1)⁻¹ = 0 := by
      have h := ((((hr₀.inv (S.β_nonzero 0)).add (hr₁'.inv (S.β_nonzero 1))).add
        ((hr₂.inv (S.β_nonzero 2)).earlier (by omega : -S.s < -S.n))).add
        ((hr₃.inv (S.β_nonzero 3)).earlier (by omega : -S.s < -S.d))).coeff
      have he := (S.potential.earlier (neg_lt_zero.mpr hs)).coeff
      rw [Fin.sum_univ_four] at he
      rw [he, add_zero, add_zero] at h
      exact h.symm
    have hOpp : S.β 1 = -(S.β 0) := by
      have h := eq_neg_of_add_eq_zero_right hC
      exact inv_injective (h.trans inv_neg.symm)
    have hS₀ : S.x 0 * S.y 0 = (S.β 0) ^ 2 := by
      have h := (S.X₀.mul S.Y₀).coeff
      rw [S.true_square, hOrd, hr₀.sq.coeff] at h
      exact h.symm
    have hS₁ : S.x 1 * S.y 1 = (S.β 0) ^ 2 := by
      have h := (S.X₁.mul S.Y₁).coeff
      rw [S.matched_square, zero_add, hr₁.sq.coeff, hOpp, neg_sq] at h
      exact h.symm
    have hAc : S.accelCoeff S.a * S.x 0 = S.x 1 * (S.β 0)⁻¹ ^ 3 := by
      have h := hUc.2
      change S.accelCoeff S.a * S.x 0 = -(S.x 1 * (S.β 1)⁻¹ ^ 3) at h
      rw [hOpp, inv_neg] at h
      linear_combination h
    have hEc : S.accelCoeff (2 * S.s) * S.y 1 = -(S.y 0 * (S.β 0)⁻¹ ^ 3) := by
      have h := hVc.2
      rwa [hm] at h
    exact closed_true_pair_two_maximal_coefficients_false S.N S.s S.a S.time_positive.ne' hj
      S.timeFactor (S.x 0) (S.x 1) (S.y 0) (S.y 1) (S.β 0) S.time_nonzero (S.β_nonzero 0)
      hS₀ hS₁ hAc hEc
  · have hV := S.minus_neighbor_force_from_attachment (by omega) (by omega) (by omega)
    have hVle := (S.accel_term S.Y₁).index_le_of hV (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
    have hU := S.plus_pair_force_from_true_edge (by omega) (by omega)
    have hEq := (S.accel_term S.X₀).compare hU hAz
      (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) (mul_ne_zero (S.x_nonzero 0) (S.weight_coeff_nonzero 0)))
    have he := hEq.1
    omega

end SaariVerification.ClosedTrueAttachedTerms
