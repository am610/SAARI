import SaariVerification.FiniteClosedTrueAttachedTerms

namespace SaariVerification.ClosedTrueAttachedTerms

open scoped LaurentSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

set_option maxHeartbeats 5900000 in
theorem plus_pair_force_from_matched_edge (S : ClosedTrueAttachedTerms k K) (hm : S.s ≤ S.m) (hn : S.n < S.m) :
    LaurentTermAt (S.derivative (S.derivative (S.X 0))) (-3 * S.m) (-(S.x 1 * S.weightCoeff 1)) := by
  rw [S.force_plus]
  change LaurentTermAt (-2 * S.X 0 * S.weight 0 - S.X 1 * S.weight 1 +
    (S.X 1 - S.X 0) * S.weight 2 + S.E 0) _ _
  rw [mul_assoc (-2 : K⸨X⸩)]
  have hX : LaurentTermAt (S.X 1 - S.X 0) 0 (S.x 1) := by
    simpa only [sub_zero] using S.X₁.sub (S.X₀.earlier S.a_positive)
  have h₀ := ((S.X₀.mul (S.weight_term 0)).neg_two_mul).earlier
    (by have := S.a_positive; omega : -3 * S.m < S.a + -3 * S.s)
  have h₁ : LaurentTermAt (S.X 1 * S.weight 1) (-3 * S.m) (S.x 1 * S.weightCoeff 1) := by
    simpa only [zero_add] using S.X₁.mul (S.weight_term 1)
  have h₂ := (hX.mul (S.weight_term 2)).earlier (by omega : -3 * S.m < 0 + -3 * S.n)
  simpa only [zero_sub, add_zero] using (((h₀.sub h₁).add h₂).add ((S.regular_E 0).earlier
    (by have := S.m_positive; omega)))

set_option maxHeartbeats 5400000 in
theorem minus_neighbor_force_from_attachment (S : ClosedTrueAttachedTerms k K)
    (h₀ : -3 * S.d < S.b - 3 * S.s) (h₁ : S.m < 3 * S.d) (h₂ : S.n < 3 * S.d) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 1))) (-3 * S.d) (S.y 2 * S.weightCoeff 3) := by
  rw [S.force_minus]
  change LaurentTermAt (-S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 -
    (S.Y 1 - S.Y 0) * S.weight 2 + S.Y 2 * S.weight 3 + S.H 1) _ _
  have he : -S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 =
      -(S.Y 0 * S.weight 0) + -2 * (S.Y 1 * S.weight 1) := by ring
  rw [he]
  have hA := (S.Y₀.mul (S.weight_term 0)).neg.earlier (by omega : -3 * S.d < S.b + -3 * S.s)
  have hB := (S.Y₁.mul (S.weight_term 1)).neg_two_mul.earlier (by omega : -3 * S.d < 2 * S.m + -3 * S.m)
  have hC := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : -3 * S.d < 2 * S.n + -3 * S.n)
  have hD : LaurentTermAt (S.Y 2 * S.weight 3) (-3 * S.d) (S.y 2 * S.weightCoeff 3) := by
    simpa only [zero_add] using S.Y₂.mul (S.weight_term 3)
  simpa only [add_zero, sub_zero, zero_add] using
    ((((hA.add hB).sub hC).add hD).add ((S.regular_H 1).earlier (by have := S.d_positive; omega)))

set_option maxHeartbeats 5400000 in
theorem minus_pair_force_from_true_edge (S : ClosedTrueAttachedTerms k K)
    (hm : S.b - 3 * S.s < -S.m) (hn : S.b - 3 * S.s < -S.n) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 0))) (S.b - 3 * S.s) (-2 * (S.y 0 * S.weightCoeff 0)) := by
  rw [S.force_minus]
  change LaurentTermAt (-2 * S.Y 0 * S.weight 0 - S.Y 1 * S.weight 1 +
    (S.Y 1 - S.Y 0) * S.weight 2 + S.H 0) _ _
  rw [mul_assoc (-2 : K⸨X⸩)]
  have h₀ : LaurentTermAt (-2 * (S.Y 0 * S.weight 0)) (S.b - 3 * S.s) (-2 * (S.y 0 * S.weightCoeff 0)) := by
    simpa only [sub_eq_add_neg, neg_mul] using (S.Y₀.mul (S.weight_term 0)).neg_two_mul
  have h₁ := (S.Y₁.mul (S.weight_term 1)).earlier (by omega : S.b - 3 * S.s < 2 * S.m + -3 * S.m)
  have h₂ := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : S.b - 3 * S.s < 2 * S.n + -3 * S.n)
  simpa only [add_zero, sub_zero] using
    (((h₀.sub h₁).add h₂).add ((S.regular_H 0).earlier (by have := S.m_positive; omega)))

set_option maxHeartbeats 5200000 in
theorem minus_attachment_force_from_attachment (S : ClosedTrueAttachedTerms k K)
    (hm : S.m < 3 * S.d) (hn : S.n < 3 * S.d) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 2))) (-3 * S.d) (-2 * (S.y 2 * S.weightCoeff 3)) := by
  rw [S.force_minus]
  change LaurentTermAt (S.Y 1 * S.weight 1 + (S.Y 1 - S.Y 0) * S.weight 2 - 2 * S.Y 2 * S.weight 3 + S.H 2) _ _
  have he : S.Y 1 * S.weight 1 + (S.Y 1 - S.Y 0) * S.weight 2 - 2 * S.Y 2 * S.weight 3 =
      S.Y 1 * S.weight 1 + (S.Y 1 - S.Y 0) * S.weight 2 + -2 * (S.Y 2 * S.weight 3) := by ring
  rw [he]
  have h₀ := (S.Y₁.mul (S.weight_term 1)).earlier (by omega : -3 * S.d < 2 * S.m + -3 * S.m)
  have h₁ := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : -3 * S.d < 2 * S.n + -3 * S.n)
  have h₂ : LaurentTermAt (S.Y 2 * S.weight 3) (-3 * S.d) (S.y 2 * S.weightCoeff 3) := by
    simpa only [zero_add] using S.Y₂.mul (S.weight_term 3)
  simpa only [add_zero, zero_add] using
    (((h₀.add h₁).add h₂.neg_two_mul).add ((S.regular_H 2).earlier (by have := S.d_positive; omega)))

set_option maxHeartbeats 5300000 in
theorem plus_attachment_force_from_matched_edge (S : ClosedTrueAttachedTerms k K)
    (hn : S.n < S.m) (hd : S.d < 3 * S.m) :
    LaurentTermAt (S.derivative (S.derivative (S.X 2))) (-3 * S.m) (S.x 1 * S.weightCoeff 1) := by
  rw [S.force_plus]
  change LaurentTermAt (S.X 1 * S.weight 1 + (S.X 1 - S.X 0) * S.weight 2 - 2 * S.X 2 * S.weight 3 + S.E 2) _ _
  have he : S.X 1 * S.weight 1 + (S.X 1 - S.X 0) * S.weight 2 - 2 * S.X 2 * S.weight 3 =
      S.X 1 * S.weight 1 + (S.X 1 - S.X 0) * S.weight 2 + -2 * (S.X 2 * S.weight 3) := by ring
  rw [he]
  have hX : LaurentTermAt (S.X 1 - S.X 0) 0 (S.x 1) := by
    simpa only [sub_zero] using S.X₁.sub (S.X₀.earlier S.a_positive)
  have h₀ : LaurentTermAt (S.X 1 * S.weight 1) (-3 * S.m) (S.x 1 * S.weightCoeff 1) := by
    simpa only [zero_add] using S.X₁.mul (S.weight_term 1)
  have h₁ := (hX.mul (S.weight_term 2)).earlier (by omega : -3 * S.m < 0 + -3 * S.n)
  have h₂ := (S.X₂.mul (S.weight_term 3)).neg_two_mul.earlier (by omega : -3 * S.m < 2 * S.d + -3 * S.d)
  simpa only [add_zero] using
    (((h₀.add h₁).add h₂).add ((S.regular_E 2).earlier (by have := S.m_positive; omega)))

set_option maxHeartbeats 5100000 in
theorem plus_pair_force_from_true_edge (S : ClosedTrueAttachedTerms k K)
    (hm : S.a - 3 * S.s < -3 * S.m) (hn : S.a - 3 * S.s < -3 * S.n) :
    LaurentTermAt (S.derivative (S.derivative (S.X 0))) (S.a - 3 * S.s) (-2 * (S.x 0 * S.weightCoeff 0)) := by
  rw [S.force_plus]
  change LaurentTermAt (-2 * S.X 0 * S.weight 0 - S.X 1 * S.weight 1 + (S.X 1 - S.X 0) * S.weight 2 + S.E 0) _ _
  rw [mul_assoc (-2 : K⸨X⸩)]
  have hX : LaurentTermAt (S.X 1 - S.X 0) 0 (S.x 1) := by
    simpa only [sub_zero] using S.X₁.sub (S.X₀.earlier S.a_positive)
  have h₀ : LaurentTermAt (-2 * (S.X 0 * S.weight 0)) (S.a - 3 * S.s) (-2 * (S.x 0 * S.weightCoeff 0)) := by
    simpa only [sub_eq_add_neg, neg_mul] using (S.X₀.mul (S.weight_term 0)).neg_two_mul
  have h₁ := (S.X₁.mul (S.weight_term 1)).earlier (by omega : S.a - 3 * S.s < 0 + -3 * S.m)
  have h₂ := (hX.mul (S.weight_term 2)).earlier (by omega : S.a - 3 * S.s < 0 + -3 * S.n)
  simpa only [add_zero, sub_zero] using
    (((h₀.sub h₁).add h₂).add ((S.regular_E 0).earlier (by have := S.m_positive; omega)))

set_option maxHeartbeats 5400000 in
theorem minus_neighbor_force_from_true_edge (S : ClosedTrueAttachedTerms k K)
    (hm : S.b - 3 * S.s < -S.m) (hn : S.b - 3 * S.s < -S.n) (hd : S.b - 3 * S.s < -3 * S.d) :
    LaurentTermAt (S.derivative (S.derivative (S.Y 1))) (S.b - 3 * S.s) (-(S.y 0 * S.weightCoeff 0)) := by
  rw [S.force_minus]
  change LaurentTermAt (-S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 -
    (S.Y 1 - S.Y 0) * S.weight 2 + S.Y 2 * S.weight 3 + S.H 1) _ _
  have he : -S.Y 0 * S.weight 0 - 2 * S.Y 1 * S.weight 1 =
      -(S.Y 0 * S.weight 0) + -2 * (S.Y 1 * S.weight 1) := by ring
  rw [he]
  have h₀ : LaurentTermAt (-(S.Y 0 * S.weight 0)) (S.b - 3 * S.s) (-(S.y 0 * S.weightCoeff 0)) := by
    simpa only [sub_eq_add_neg, neg_mul] using (S.Y₀.mul (S.weight_term 0)).neg
  have h₁ := (S.Y₁.mul (S.weight_term 1)).neg_two_mul.earlier (by omega : S.b - 3 * S.s < 2 * S.m + -3 * S.m)
  have h₂ := (S.Ydiff.mul (S.weight_term 2)).earlier (by omega : S.b - 3 * S.s < 2 * S.n + -3 * S.n)
  have h₃ := (S.Y₂.mul (S.weight_term 3)).earlier (by omega : S.b - 3 * S.s < 0 + -3 * S.d)
  simpa only [add_zero, sub_zero] using
    ((((h₀.add h₁).sub h₂).add h₃).add ((S.regular_H 1).earlier (by have := S.m_positive; omega)))

end SaariVerification.ClosedTrueAttachedTerms
