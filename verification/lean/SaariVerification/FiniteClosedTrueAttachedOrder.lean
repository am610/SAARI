import SaariVerification.FiniteClosedTrueAttachedDominant

namespace SaariVerification.ClosedTrueAttachedTerms

open scoped LaurentSeries

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

set_option maxRecDepth 4100 in
set_option maxHeartbeats 12100000 in
/-- The true edge has maximal signed-length order. Either the largest
nontrue inner edge or the attachment shares that order. -/
theorem true_edge_maximal (S : ClosedTrueAttachedTerms k K) :
    S.m ≤ S.s ∧ S.d ≤ S.s ∧ S.n < S.s ∧ (S.m = S.s ∨ S.d = S.s) := by
  have ha := S.a_positive
  have hb := S.b_positive
  have hs := S.s_positive
  have hm := S.m_positive
  have hd := S.d_positive
  have hOrd := S.true_orders
  have hn := S.smaller_order_le_true_minus
  have hn' : S.n < S.s := by omega
  have hM : S.m ≤ S.s := by
    apply le_of_not_gt
    intro hBig
    have hdm : S.d ≤ S.m := by
      apply le_of_not_gt
      intro h
      apply S.largest_order_not_unique 3
      intro i hi
      fin_cases i
      · change S.s < S.d; omega
      · exact h
      · change S.n < S.d; omega
      · exact (hi rfl).elim
    have hmd : S.m ≤ S.d := by
      apply le_of_not_gt
      intro h
      apply S.largest_order_not_unique 1
      intro i hi
      fin_cases i
      · exact hBig
      · exact (hi rfl).elim
      · change S.n < S.m; omega
      · exact h
    have hEq := le_antisymm hdm hmd
    have hV := S.minus_neighbor_force_from_attachment (by omega) (by omega) (by omega)
    have hBound := (S.accel_term S.Y₁).index_le_of hV (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
    have hU := S.plus_pair_force_from_matched_edge (by omega) (by omega)
    have hU₀ := (S.accel_term S.X₀).compare hU
      (mul_ne_zero (S.accel_coeff_nonzero ha.ne' (by omega)) (S.x_nonzero 0))
      (neg_ne_zero.mpr (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1)))
    omega
  have hD : S.d ≤ S.s := by
    apply le_of_not_gt
    intro h
    apply S.largest_order_not_unique 3
    intro i hi
    fin_cases i
    · exact h
    · change S.m < S.d; omega
    · change S.n < S.d; omega
    · exact (hi rfl).elim
  refine ⟨hM, hD, hn', ?_⟩
  rcases eq_or_lt_of_le hM with he | hLt
  · exact Or.inl he
  rcases eq_or_lt_of_le hD with he | hLt'
  · exact Or.inr he
  exfalso
  apply S.largest_order_not_unique 0
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact hLt
  · exact hn'
  · exact hLt'

set_option maxRecDepth 4100 in
set_option maxHeartbeats 9500000 in
/-- The leading true-pair minus difference is linear in physical
time. The acceleration order is subcritical at the maximal length. -/
theorem true_minus_order_eq_time (S : ClosedTrueAttachedTerms k K) : 3 * S.s < 2 * S.N ∧ S.b = S.N := by
  obtain ⟨hM, hD, hn, hMatch⟩ := S.true_edge_maximal
  have ha := S.a_positive
  have hb := S.b_positive
  have hs := S.s_positive
  have hOrd := S.true_orders
  have hBelow : 3 * S.s < 2 * S.N := by
    rcases hMatch with he | he
    · have hU := S.plus_pair_force_from_matched_edge (by omega) (by omega)
      have h := (S.accel_term S.X₀).index_le_of hU
        (neg_ne_zero.mpr (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1)))
      omega
    · have hW := S.minus_attachment_force_from_attachment (by omega) (by omega)
      have h : LaurentTermAt (S.derivative (S.derivative (S.Y 2))) (-2 * S.N) 0 := by
        simpa only [accelCoeff, zero_sub, neg_mul, Int.cast_zero, mul_zero, zero_mul] using S.accel_term S.Y₂
      have hl := h.strict_of_zero (hW.ne_zero
        (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))))
      rw [hW.order_eq (mul_ne_zero (by norm_num : (-2 : K) ≠ 0)
        (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3)))] at hl
      omega
  refine ⟨hBelow, ?_⟩
  by_contra he
  have hU := S.minus_pair_force_from_true_edge (by omega) (by omega)
  have h := (S.accel_term S.Y₀).compare hU
    (mul_ne_zero (S.accel_coeff_nonzero hb.ne' he) (S.y_nonzero 0))
    (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) (mul_ne_zero (S.y_nonzero 0) (S.weight_coeff_nonzero 0)))
  omega

end SaariVerification.ClosedTrueAttachedTerms
