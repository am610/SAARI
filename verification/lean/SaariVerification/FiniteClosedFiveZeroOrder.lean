import SaariVerification.FiniteClosedFiveZeroLeading

namespace SaariVerification.ClosedFiveZeroTerms

open scoped LaurentSeries

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

set_option maxRecDepth 4400 in
set_option maxHeartbeats 15800000 in
/-- Only the true pair and the specified nontrue inner edge can
have maximal signed-length order in a five-zero chart. -/
theorem only_true_and_one_nontrue_maximal (S : ClosedFiveZeroTerms k K) :
    S.m = S.s ∧ 2 * S.n = S.b ∧ S.d < S.s ∧ S.e < S.s ∧
      S.a = 2 * S.N - 3 * S.s ∧ S.a < S.N := by
  have hs := S.s_positive
  have hm := S.m_positive
  have ha := S.a_positive
  have hb := S.b_positive
  have hN := S.time_positive
  have hn := S.n_le_m
  have hd := S.d_le_m
  have he := S.e_le_m
  have hSum := S.true_orders
  have hS : S.s ≤ S.m := by
    apply le_of_not_gt
    intro h
    apply S.largest_order_not_unique 0
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact h
    · change S.n < S.s; omega
    · change S.d < S.s; omega
    · change S.e < S.s; omega
  have hNorder := S.n_order hS
  have hn' : S.n < S.m := by omega
  obtain ⟨hU, hW⟩ := S.plus_forces_from_maximal_edge hS hn'
  have hU₀ : -(S.x 1 * S.weightCoeff 1) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1))
  have hAle := (S.accel_term S.X₀).index_le_of hU hU₀
  have haN : S.a < S.N := by omega
  have hAc := (S.accel_term S.X₀).compare hU
    (mul_ne_zero (S.accel_coeff_nonzero ha.ne' haN.ne) (S.x_nonzero 0)) hU₀
  have hA : S.a = 2 * S.N - 3 * S.m := by have := hAc.1; omega
  have hD : S.d < S.m := by
    apply lt_of_le_of_ne hd
    intro hd'
    have hA₃ := S.minus_attachment_first_term
    rw [hd'] at hA₃
    have hV := S.minus_neighbor_two_terms (-3 * S.m) (by omega) (by omega) (by omega) 0 _
      (S.minus_true_term.earlier (by omega)) hA₃
    have hV₀ : -0 - S.y 2 * S.weightCoeff 3 ≠ 0 := by
      simpa only [neg_zero, zero_sub] using neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
    have hVle := (S.accel_term S.Y₁).index_le_of hV hV₀
    omega
  have hE : S.e < S.m := by
    apply lt_of_le_of_ne he
    intro he'
    have hDorder := S.d_order (by omega : S.a < 2 * S.e)
    have hA₄ := S.minus_attachment_second_term
    rw [he'] at hA₄
    have hF := S.minus_pair_two_exterior_terms (-3 * S.m) (by omega) (by omega) (by omega) (by omega) 0 _
      (S.minus_attachment_first_term.earlier (by omega)) hA₄
    have hF₀ : -0 + S.y 2 * S.weightCoeff 4 ≠ 0 := by
      simpa only [neg_zero, zero_add] using mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 4)
    have hFle := (S.accel_term S.Y₀).index_le_of hF hF₀
    have hbN : S.b < S.N := by omega
    have hBc := (S.accel_term S.Y₀).compare hF
      (mul_ne_zero (S.accel_coeff_nonzero hb.ne' hbN.ne) (S.y_nonzero 0)) hF₀
    have hB : S.b = S.a := by have := hBc.1; omega
    rcases eq_or_lt_of_le hS with heq | hLt
    · have hV := S.accel_term S.Y₁
      have hV0 : 2 * S.m = S.N := by omega
      have hV' : LaurentTermAt (S.derivative (S.derivative (S.Y 1))) (-2 * S.s) 0 := by
        have hCast : ((2 * S.m : ℤ) : K) = (S.N : K) := congrArg (Int.cast : ℤ → K) hV0
        simpa only [accelCoeff, hCast, sub_self, mul_zero, zero_mul,
          show 2 * S.m - 2 * S.N = -2 * S.s by omega] using hV
      have hT := S.minus_true_term
      rw [show S.b - 3 * S.s = -2 * S.s by omega] at hT
      have hF' := S.minus_neighbor_two_terms (-2 * S.s) (by omega) (by omega) (by omega) _ 0 hT
        (S.minus_attachment_first_term.earlier (by omega))
      have hZero := hF'.coeff.symm.trans hV'.coeff
      rw [sub_zero] at hZero
      exact (neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 0) (S.weight_coeff_nonzero 0))) hZero
    · let j := 2 * S.m - 2 * S.N
      have hV := S.accel_term S.Y₁
      have hF' := S.minus_neighbor_two_terms j (by dsimp only [j]; omega)
        (by dsimp only [j]; omega) (by dsimp only [j]; omega) 0 0
        (S.minus_true_term.earlier (by dsimp only [j]; omega))
        (S.minus_attachment_first_term.earlier (by dsimp only [j]; omega))
      have hZero := hV.coeff.symm.trans hF'.coeff
      rw [neg_zero, sub_self] at hZero
      exact mul_ne_zero (S.accel_coeff_nonzero (by omega) (by omega)) (S.y_nonzero 1) hZero
  have hsm : S.m = S.s := by
    apply le_antisymm _ hS
    apply le_of_not_gt
    intro h
    apply S.largest_order_not_unique 1
    intro i hi
    fin_cases i
    · exact h
    · exact (hi rfl).elim
    · exact hn'
    · exact hD
    · exact hE
  exact ⟨hsm, hNorder, by omega, by omega, by omega, haN⟩

end SaariVerification.ClosedFiveZeroTerms
