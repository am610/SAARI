import SaariVerification.FiniteClosedFiveZeroOrder
import SaariVerification.FiniteClosedTruePairCoefficient

namespace SaariVerification.ClosedFiveZeroTerms

open scoped LaurentSeries BigOperators

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

set_option maxRecDepth 5100 in
set_option maxHeartbeats 20900000 in
/-- At a five-zero chart the only competing exterior force occurs
strictly after the true-pair force in the small neighbor equation.
Both leading balances then violate the rational order constraint. -/
theorem impossible (S : ClosedFiveZeroTerms k K) : False := by
  obtain ⟨hm, hn, hd, he, ha, haN⟩ := S.only_true_and_one_nontrue_maximal
  have hs := S.s_positive
  have hap := S.a_positive
  have hbp := S.b_positive
  have hN := S.time_positive
  have hOrd := S.true_orders
  have hn' : S.n < S.s := by omega
  have hCode : S.b - 3 * S.s = 2 * S.m - 2 * S.N := by omega
  obtain ⟨hU, hW⟩ := S.plus_forces_from_maximal_edge (by omega) (by omega)
  have hDlate : S.b - 3 * S.s < -3 * S.d := by
    by_cases hB : S.b = S.N
    · apply lt_of_not_ge
      intro hGe
      rcases lt_or_eq_of_le hGe with hlt | heq
      · have hV := S.minus_neighbor_two_terms (-3 * S.d) (by have := S.d_positive; omega)
          (by omega) (by omega) 0 _ (S.minus_true_term.earlier hlt) S.minus_attachment_first_term
        have hV₀ : -0 - S.y 2 * S.weightCoeff 3 ≠ 0 := by
          simpa only [neg_zero, zero_sub] using neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
        have hVle := (S.accel_term S.Y₁).index_le_of hV hV₀
        omega
      · have hWle := (S.accel_term S.X₂).index_le_of hW
          (neg_ne_zero.mpr (mul_ne_zero (S.x_nonzero 1) (S.weight_coeff_nonzero 1)))
        omega
    have hAccNZ := mul_ne_zero (S.accel_coeff_nonzero hbp.ne' hB) (S.y_nonzero 0)
    let j := S.b - 2 * S.N
    have hj : j < 0 := by dsimp only [j]; omega
    have hj₀ : j < S.b - 3 * S.s := by dsimp only [j]; omega
    have hj₁ : j < -S.m := by dsimp only [j]; omega
    have hj₂ : j < -S.n := by dsimp only [j]; omega
    have hD_or_E : -3 * S.d ≤ j ∨ -3 * S.e ≤ j := by
      by_cases hD : -3 * S.d ≤ j
      · exact Or.inl hD
      by_cases hE : -3 * S.e ≤ j
      · exact Or.inr hE
      exfalso
      have hF := S.minus_pair_two_exterior_terms j hj hj₀ hj₁ hj₂ 0 0
        (S.minus_attachment_first_term.earlier (lt_of_not_ge hD))
        (S.minus_attachment_second_term.earlier (lt_of_not_ge hE))
      have h := (S.accel_term S.Y₀).coeff.symm.trans hF.coeff
      rw [neg_zero, add_zero] at h
      exact hAccNZ h
    by_cases hAdj : S.e ≤ S.d
    · exfalso
      have hdJ : -3 * S.d ≤ j := by rcases hD_or_E with hd | he <;> omega
      have hDOrd : S.a < 2 * S.d := by dsimp only [j] at hdJ; omega
      have hEOrd := S.e_order hDOrd
      have hF := S.minus_pair_two_exterior_terms (-3 * S.d) (by have := S.d_positive; omega)
        (by omega) (by omega) (by omega) _ 0 S.minus_attachment_first_term
        (S.minus_attachment_second_term.earlier (by omega))
      have hF₀ : -(S.y 2 * S.weightCoeff 3) + 0 ≠ 0 := by
        simpa only [add_zero] using neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
      have hEq := ((S.accel_term S.Y₀).compare hF hAccNZ hF₀).1
      have hV := S.minus_neighbor_two_terms (-3 * S.d) (by have := S.d_positive; omega)
        (by omega) (by omega) 0 _ (S.minus_true_term.earlier (by omega)) S.minus_attachment_first_term
      have hV₀ : -0 - S.y 2 * S.weightCoeff 3 ≠ 0 := by
        simpa only [neg_zero, zero_sub] using neg_ne_zero.mpr (mul_ne_zero (S.y_nonzero 2) (S.weight_coeff_nonzero 3))
      have hVle := (S.accel_term S.Y₁).index_le_of hV hV₀
      omega
    · have heJ : -3 * S.e ≤ j := by rcases hD_or_E with hd | he <;> omega
      have hEOrd : S.a < 2 * S.e := by dsimp only [j] at heJ; omega
      have hDOrd := S.d_order hEOrd
      omega
  have hV := S.minus_neighbor_two_terms (S.b - 3 * S.s) (by omega) (by omega) (by omega) _ 0
    S.minus_true_term (S.minus_attachment_first_term.earlier hDlate)
  have hVc : S.accelCoeff (2 * S.s) * S.y 1 = -(S.y 0 * S.weightCoeff 0) := by
    have h := (S.accel_term S.Y₁).coeff
    rw [← hCode] at h
    have he := h.symm.trans hV.coeff
    simpa only [hm, sub_zero] using he
  have hUc : S.accelCoeff S.a * S.x 0 = -(S.x 1 * S.weightCoeff 1) := by
    have h := (S.accel_term S.X₀).coeff
    rw [show S.a - 2 * S.N = -3 * S.m by omega] at h
    exact h.symm.trans hU.coeff
  have hr₀ : LaurentTermAt (S.r 0) S.s (S.β 0) := S.length_term 0
  have hr₁ : LaurentTermAt (S.r 1) S.m (S.β 1) := S.length_term 1
  have hr₂ : LaurentTermAt (S.r 2) S.n (S.β 2) := S.length_term 2
  have hr₃ : LaurentTermAt (S.r 3) S.d (S.β 3) := S.length_term 3
  have hr₄ : LaurentTermAt (S.r 4) S.e (S.β 4) := S.length_term 4
  have hr₁' : LaurentTermAt (S.r 1) S.s (S.β 1) := by rwa [hm] at hr₁
  have hPot : (S.β 0)⁻¹ + (S.β 1)⁻¹ = 0 := by
    have h := (((((hr₀.inv (S.β_nonzero 0)).add (hr₁'.inv (S.β_nonzero 1))).add
      ((hr₂.inv (S.β_nonzero 2)).earlier (by omega : -S.s < -S.n))).add
      ((hr₃.inv (S.β_nonzero 3)).earlier (by omega : -S.s < -S.d))).add
      ((hr₄.inv (S.β_nonzero 4)).earlier (by omega : -S.s < -S.e))).coeff
    have heq : (S.r 0)⁻¹ + (S.r 1)⁻¹ + (S.r 2)⁻¹ + (S.r 3)⁻¹ + (S.r 4)⁻¹ = ∑ i, (S.r i)⁻¹ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      abel
    rw [heq, (S.potential.earlier (neg_lt_zero.mpr hs)).coeff, add_zero, add_zero, add_zero] at h
    exact h.symm
  have hOpp : S.β 1 = -(S.β 0) := inv_injective ((eq_neg_of_add_eq_zero_right hPot).trans inv_neg.symm)
  have hS₀ : S.x 0 * S.y 0 = (S.β 0) ^ 2 := by
    have h := (S.X₀.mul S.Y₀).coeff
    rw [S.true_square, hOrd, hr₀.sq.coeff] at h
    exact h.symm
  have hS₁ : S.x 1 * S.y 1 = (S.β 0) ^ 2 := by
    have h := (S.X₁.mul S.Y₁).coeff
    rw [S.matched_square, zero_add, hr₁.sq.coeff, hOpp, neg_sq] at h
    exact h.symm
  change S.accelCoeff S.a * S.x 0 = -(S.x 1 * (S.β 1)⁻¹ ^ 3) at hUc
  rw [hOpp, inv_neg] at hUc
  exact closed_true_pair_two_maximal_coefficients_false S.N S.s S.a hN.ne' ha S.timeFactor
    (S.x 0) (S.x 1) (S.y 0) (S.y 1) (S.β 0) S.time_nonzero (S.β_nonzero 0) hS₀ hS₁
    (by change S.accelCoeff S.a * S.x 0 = _; linear_combination hUc) hVc

end SaariVerification.ClosedFiveZeroTerms
