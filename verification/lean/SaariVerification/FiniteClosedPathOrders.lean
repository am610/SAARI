import SaariVerification.FiniteAlternatingPathForces
import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

theorem LaurentTermAt.neg_two_mul {K : Type*} [Field K]
    {v : K⸨X⸩} {j : ℤ} {a : K} (h : LaurentTermAt v j a) :
    LaurentTermAt (-2 * v) j (-2 * a) := by
  have he := (LaurentTermAt.const (-2 : K)).mul h
  simpa only [← HahnSeries.C_apply, map_neg, map_ofNat, zero_add] using he

set_option maxHeartbeats 9400000 in
/-- At a closed alternating path with opposite limiting large end
components, the resonant and nonresonant time orders have different
necessary middle-length orders. -/
theorem closed_alternating_path_relative_orders {K : Type*} [Field K] [CharZero K]
    (N s m : ℤ) (hN : 0 < N) (hm : 0 < m) (hms : m < s)
    (a : K) (ha : a ≠ 0) (X Y W F G E H : Fin 3 → K⸨X⸩)
    (x y w : Fin 3 → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hYop : y 2 = -y 0) (hWop : w 2 = -w 0)
    (hX₀ : LaurentTermAt (X 0) (2 * s) (x 0)) (hX₁ : LaurentTermAt (X 1) 0 (x 1))
    (hX₂ : LaurentTermAt (X 2) (2 * s) (x 2))
    (hY₀ : LaurentTermAt (Y 0) 0 (y 0)) (hY₁ : LaurentTermAt (Y 1) (2 * m) (y 1))
    (hY₂ : LaurentTermAt (Y 2) 0 (y 2))
    (hW₀ : LaurentTermAt (W 0) (-3 * s) (w 0)) (hW₁ : LaurentTermAt (W 1) (-3 * m) (w 1))
    (hW₂ : LaurentTermAt (W 2) (-3 * s) (w 2))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hF : ∀ i, F i = alternatingPathRelativeForce X W i + E i)
    (hG : ∀ i, G i = alternatingPathRelativeForce Y W i + H i) :
    let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
    LaurentTermAt (G 0) (-2 * N) 0 →
    LaurentTermAt (F 0) (2 * s - 2 * N) (A (2 * s) * x 0) →
    LaurentTermAt (F 2) (2 * s - 2 * N) (A (2 * s) * x 2) →
    LaurentTermAt (G 1) (2 * m - 2 * N) (A (2 * m) * y 1) →
    3 * s < 2 * N ∧
      ((2 * s = N ∧ s < 2 * m) ∨
        (2 * s ≠ N ∧ 2 * s + 3 * m = 2 * N ∧ x 2 = -x 0)) := by
  intro A hdY₀ hdX₀ hdX₂ hdY₁
  have hs : 0 < s := hm.trans hms
  have hNonzero (j : ℤ) (hj : 0 < j) (h : j ≠ N) : A j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hj.ne'))
      (sub_ne_zero.mpr (Int.cast_injective.ne h))
  have hY0 : LaurentTermAt (Y 0 * W 0) (-3 * s) (y 0 * w 0) := by
    simpa only [zero_add] using hY₀.mul hW₀
  have hY1 : LaurentTermAt (Y 1 * W 1) (-m) (y 1 * w 1) := by
    convert hY₁.mul hW₁ using 1
    omega
  have hY2 : LaurentTermAt (Y 2 * W 2) (-3 * s) (y 2 * w 2) := by
    simpa only [zero_add] using hY₂.mul hW₂
  have hYTime : LaurentTermAt (G 0) (-3 * s) (-2 * (y 0 * w 0)) := by
    rw [hG 0]
    change LaurentTermAt (-2 * Y 0 * W 0 - Y 1 * W 1 + H 0) _ _
    rw [mul_assoc (-2 : K⸨X⸩)]
    simpa only [sub_zero, add_zero] using (hY0.neg_two_mul.sub (hY1.earlier (by omega))).add
      ((hH 0).earlier (by omega))
  have hTime : 3 * s < 2 * N := by
    have h := hdY₀.index_le_of hYTime (mul_ne_zero (by norm_num) (mul_ne_zero (hy 0) (hw 0)))
    have hne : -3 * s ≠ -2 * N := by
      intro he
      rw [he] at hYTime
      exact mul_ne_zero (by norm_num : (-2 : K) ≠ 0) (mul_ne_zero (hy 0) (hw 0))
        (hYTime.coeff.symm.trans hdY₀.coeff)
    omega
  refine ⟨hTime, ?_⟩
  by_cases h : 2 * s = N
  · left
    refine ⟨h, ?_⟩
    have hYSmall : LaurentTermAt (G 1) (-3 * s) 0 := by
      rw [hG 1]
      change LaurentTermAt (-Y 0 * W 0 - 2 * Y 1 * W 1 + Y 2 * W 2 + H 1) _ _
      rw [neg_mul, sub_eq_add_neg, show (-(2 * Y 1 * W 1) : K⸨X⸩) = -2 * (Y 1 * W 1) by ring]
      have he := (((hY0.neg.add (hY1.neg_two_mul.earlier (by omega))).add hY2).add
        ((hH 1).earlier (by omega)))
      simp only [hYop, hWop, neg_mul_neg, add_zero, neg_add_cancel] at he
      exact he
    apply lt_of_not_ge
    intro hm'
    have hD : A (2 * m) * y 1 ≠ 0 := mul_ne_zero (hNonzero (2 * m) (by omega) (by omega)) (hy 1)
    have hEq : A (2 * m) * y 1 = 0 := by
      rcases lt_or_eq_of_le (show 2 * m - 2 * N ≤ -3 * s by omega) with hlt | he
      · exact hdY₁.coeff.symm.trans (hYSmall.earlier hlt).coeff
      · rw [he] at hdY₁
        exact hdY₁.coeff.symm.trans hYSmall.coeff
    exact hD hEq
  · right
    have hX0 : LaurentTermAt (X 0 * W 0) (-s) (x 0 * w 0) := by
      convert hX₀.mul hW₀ using 1
      omega
    have hX1 : LaurentTermAt (X 1 * W 1) (-3 * m) (x 1 * w 1) := by
      simpa only [zero_add] using hX₁.mul hW₁
    have hX2 : LaurentTermAt (X 2 * W 2) (-s) (x 2 * w 2) := by
      convert hX₂.mul hW₂ using 1
      omega
    have hd₀ : A (2 * s) * x 0 ≠ 0 := mul_ne_zero (hNonzero (2 * s) (by omega) h) (hx 0)
    have hd₂ : A (2 * s) * x 2 ≠ 0 := mul_ne_zero (hNonzero (2 * s) (by omega) h) (hx 2)
    have hGap : s < 3 * m := by
      apply lt_of_not_ge
      intro hGap
      have hBound : LaurentTermAt (F 0) (2 * s - 2 * N) 0 := by
        rw [hF 0]
        change LaurentTermAt (-2 * X 0 * W 0 - X 1 * W 1 + E 0) _ _
        rw [mul_assoc (-2 : K⸨X⸩)]
        simpa only [sub_zero, add_zero] using
          (((hX0.neg_two_mul.earlier (by omega : 2 * s - 2 * N < -s)).sub
            (hX1.earlier (by omega))).add ((hE 0).earlier (by omega)))
      exact hd₀ (hdX₀.coeff.symm.trans hBound.coeff)
    have hDominant₀ : LaurentTermAt (F 0) (-3 * m) (-(x 1 * w 1)) := by
      rw [hF 0]
      change LaurentTermAt (-2 * X 0 * W 0 - X 1 * W 1 + E 0) _ _
      rw [mul_assoc (-2 : K⸨X⸩)]
      simpa only [zero_sub, add_zero] using
        ((hX0.neg_two_mul.earlier (by omega : -3 * m < -s)).sub hX1).add
          ((hE 0).earlier (by omega))
    have hDominant₂ : LaurentTermAt (F 2) (-3 * m) (x 1 * w 1) := by
      rw [hF 2]
      change LaurentTermAt (X 1 * W 1 - 2 * X 2 * W 2 + E 2) _ _
      rw [sub_eq_add_neg, show (-(2 * X 2 * W 2) : K⸨X⸩) = -2 * (X 2 * W 2) by ring]
      simpa only [add_zero] using (hX1.add (hX2.neg_two_mul.earlier (by omega : -3 * m < -s))).add
        ((hE 2).earlier (by omega))
    have h₀ := hdX₀.compare hDominant₀ hd₀ (neg_ne_zero.mpr (mul_ne_zero (hx 1) (hw 1)))
    have h₂ := hdX₂.compare hDominant₂ hd₂ (mul_ne_zero (hx 1) (hw 1))
    refine ⟨h, by have := h₀.1; omega, ?_⟩
    apply mul_left_cancel₀ (hNonzero (2 * s) (by omega) h)
    rw [h₂.2, mul_neg, h₀.2, neg_neg]

end

end SaariVerification
