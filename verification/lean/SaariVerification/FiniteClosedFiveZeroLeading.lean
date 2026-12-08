import SaariVerification.FiniteClosedFiveZeroTerms

namespace SaariVerification.ClosedFiveZeroTerms

open scoped LaurentSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

set_option maxHeartbeats 7800000 in
theorem plus_forces_from_maximal_edge (S : ClosedFiveZeroTerms k K) (hs : S.s ≤ S.m) (hn : S.n < S.m) :
    LaurentTermAt (S.derivative (S.derivative (S.X 0))) (-3 * S.m) (-(S.x 1 * S.weightCoeff 1)) ∧
      LaurentTermAt (S.derivative (S.derivative (S.X 2))) (-3 * S.m) (-(S.x 1 * S.weightCoeff 1)) := by
  have ha := S.a_positive
  have hm := S.m_positive
  have hd := S.d_le_m
  have he := S.e_le_m
  have h₀ := (S.X₀.mul (S.weight_term 0)).earlier (by omega : -3 * S.m < S.a + -3 * S.s)
  have h₁ : LaurentTermAt (S.X 1 * S.weight 1) (-3 * S.m) (S.x 1 * S.weightCoeff 1) := by
    simpa only [zero_add] using S.X₁.mul (S.weight_term 1)
  have h₂ := (S.Vdiff_plus.mul (S.weight_term 2)).earlier (by omega : -3 * S.m < 0 + -3 * S.n)
  have h₃ := (S.X₂.mul (S.weight_term 3)).earlier (by omega : -3 * S.m < 2 * S.d + -3 * S.d)
  have h₄ := (S.Xdiff.mul (S.weight_term 4)).earlier (by omega : -3 * S.m < 2 * S.e + -3 * S.e)
  constructor
  · rw [S.force_plus]
    change LaurentTermAt (-2 * S.X 0 * S.weight 0 - S.X 1 * S.weight 1 + (S.X 1 - S.X 0) * S.weight 2 -
      S.X 2 * S.weight 3 + (S.X 2 - S.X 0) * S.weight 4 + S.EX 0) _ _
    rw [mul_assoc (-2 : K⸨X⸩)]
    simpa only [mul_zero, zero_sub, add_zero, sub_zero] using
      (((((h₀.neg_two_mul.sub h₁).add h₂).sub h₃).add h₄).add ((S.regular_EX 0).earlier (by omega)))
  · rw [S.force_plus]
    change LaurentTermAt (-S.X 0 * S.weight 0 - S.X 1 * S.weight 1 - 2 * S.X 2 * S.weight 3 -
      (S.X 2 - S.X 0) * S.weight 4 + S.EX 2) _ _
    have hx : -S.X 0 * S.weight 0 - S.X 1 * S.weight 1 - 2 * S.X 2 * S.weight 3 =
        -(S.X 0 * S.weight 0) - S.X 1 * S.weight 1 + -2 * (S.X 2 * S.weight 3) := by ring
    rw [hx]
    simpa only [neg_zero, zero_sub, mul_zero, add_zero, sub_zero] using
      ((((h₀.neg.sub h₁).add h₃.neg_two_mul).sub h₄).add ((S.regular_EX 2).earlier (by omega)))

set_option maxHeartbeats 6400000 in
theorem minus_pair_two_exterior_terms (S : ClosedFiveZeroTerms k K) (j : ℤ) (hj : j < 0)
    (h₀ : j < S.b - 3 * S.s) (h₁ : j < -S.m) (h₂ : j < -S.n) (c₃ c₄ : K)
    (h₃ : LaurentTermAt (S.Y 2 * S.weight 3) j c₃)
    (h₄ : LaurentTermAt ((S.Y 2 - S.Y 0) * S.weight 4) j c₄) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 0))) j (-c₃ + c₄) := by
  rw [S.force_minus]
  change LaurentTermAt (-2 * S.Y 0 * S.weight 0 - S.Y 1 * S.weight 1 + (S.Y 1 - S.Y 0) * S.weight 2 -
    S.Y 2 * S.weight 3 + (S.Y 2 - S.Y 0) * S.weight 4 + S.EY 0) _ _
  rw [mul_assoc (-2 : K⸨X⸩)]
  have hA := (S.Y₀.mul (S.weight_term 0)).earlier (by omega : j < S.b + -3 * S.s)
  have hB := (S.Y₁.mul (S.weight_term 1)).earlier (by omega : j < 2 * S.m + -3 * S.m)
  have hC := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : j < 2 * S.n + -3 * S.n)
  simpa only [mul_zero, add_zero, zero_sub, sub_zero] using
    (((((hA.neg_two_mul.sub hB).add hC).sub h₃).add h₄).add ((S.regular_EY 0).earlier hj))

set_option maxHeartbeats 6500000 in
theorem minus_neighbor_two_terms (S : ClosedFiveZeroTerms k K) (j : ℤ) (hj : j < 0)
    (h₁ : j < -S.m) (h₂ : j < -S.n) (c₀ c₃ : K)
    (h₀ : LaurentTermAt (S.Y 0 * S.weight 0) j c₀)
    (h₃ : LaurentTermAt (S.Y 2 * S.weight 3) j c₃) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 1))) j (-c₀ - c₃) := by
  rw [S.force_minus]
  change LaurentTermAt (-S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 - (S.Y 1 - S.Y 0) * S.weight 2 -
    S.Y 2 * S.weight 3 + S.EY 1) _ _
  have he : -S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 =
      -(S.Y 0 * S.weight 0) + -2 * (S.Y 1 * S.weight 1) := by ring
  rw [he]
  have hB := (S.Y₁.mul (S.weight_term 1)).earlier (by omega : j < 2 * S.m + -3 * S.m)
  have hC := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : j < 2 * S.n + -3 * S.n)
  simpa only [mul_zero, add_zero, sub_zero] using
    ((((h₀.neg.add hB.neg_two_mul).sub hC).sub h₃).add ((S.regular_EY 1).earlier hj))

theorem minus_true_term (S : ClosedFiveZeroTerms k K) :
    LaurentTermAt (S.Y 0 * S.weight 0) (S.b - 3 * S.s) (S.y 0 * S.weightCoeff 0) := by
  simpa only [sub_eq_add_neg, neg_mul] using S.Y₀.mul (S.weight_term 0)

theorem minus_attachment_first_term (S : ClosedFiveZeroTerms k K) :
    LaurentTermAt (S.Y 2 * S.weight 3) (-3 * S.d) (S.y 2 * S.weightCoeff 3) := by
  simpa only [zero_add] using S.Y₂.mul (S.weight_term 3)

theorem minus_attachment_second_term (S : ClosedFiveZeroTerms k K) :
    LaurentTermAt ((S.Y 2 - S.Y 0) * S.weight 4) (-3 * S.e) (S.y 2 * S.weightCoeff 4) := by
  simpa only [zero_add] using S.Wdiff_minus.mul (S.weight_term 4)

end SaariVerification.ClosedFiveZeroTerms
