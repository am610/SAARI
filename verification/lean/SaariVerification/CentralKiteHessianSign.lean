import SaariVerification.CentralKiteRootIntervals

namespace SaariVerification

/-- Hessian contraction in the direction with vertical velocities 1
and -1 at the axial bodies and horizontal velocities -1/z and 1/z
at the reflected pair. The two remaining edge lengths are b and d. -/
noncomputable def centralKiteHessianValue (z t b d : ℝ) : ℝ :=
  4 * ((z ^ 3)⁻¹ - 1) +
    (3 / (2 * z ^ 2)) * ((t - 1 - z ^ 2) ^ 2 / b ^ 5 + (t + 1 + z ^ 2) ^ 2 / d ^ 5)

private theorem centralKiteHessian_equilateral {z b d : ℝ} (hz : 0 < z) (hz2 : z ^ 2 = 3)
    (hb : 0 < b) (hd : 0 < d) (hb2 : 4 * b ^ 2 = z ^ 2 + (1 - 2) ^ 2)
    (hd2 : 4 * d ^ 2 = z ^ 2 + (1 + 2) ^ 2) : centralKiteHessianValue z 2 b d < 0 := by
  have hb1 : b = 1 := (sq_eq_sq₀ hb.le (by norm_num : (0 : ℝ) ≤ 1)).mp (by nlinarith only [hb2, hz2])
  have hdz : d = z := (sq_eq_sq₀ hd.le hz.le).mp (by nlinarith only [hd2, hz2])
  have hz3 : z ^ 3 = 3 * z := by linear_combination z * hz2
  have hz5 : z ^ 5 = 9 * z := by linear_combination (z ^ 3 + 3 * z) * hz2
  have hFormula : centralKiteHessianValue z 2 b d = 10 / (3 * z) - 2 := by
    rw [centralKiteHessianValue, hb1, hdz, hz3, hz5, hz2]
    field_simp [hz.ne']
    ring
  have hzLo : (5 / 3 : ℝ) < z := (pow_lt_pow_iff_left₀ (by norm_num) hz.le (by decide : (2 : ℕ) ≠ 0)).mp
    (by rw [hz2]; norm_num)
  rw [hFormula, sub_lt_zero, div_lt_iff₀ (by positivity : 0 < 3 * z)]
  linarith only [hzLo]

private theorem centralKiteHessian_concave_box {z t b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hz : (1714000 / 1000000 : ℝ) ≤ z ∧ z < 1714001 / 1000000)
    (ht : (211 / 100 : ℝ) < t ∧ t < 212 / 100)
    (hb2 : 4 * b ^ 2 = z ^ 2 + (1 - t) ^ 2)
    (hd2 : 4 * d ^ 2 = z ^ 2 + (1 + t) ^ 2) : centralKiteHessianValue z t b d < 0 := by
  have hzPos : 0 < z := by linarith only [hz.1]
  have hzLo : (171 / 100 : ℝ) < z := by linarith only [hz.1]
  have hzHi : z < (172 / 100 : ℝ) := by linarith only [hz.2]
  have hz2Lo := pow_lt_pow_left₀ hzLo (by norm_num : (0 : ℝ) ≤ 171 / 100) (by decide : (2 : ℕ) ≠ 0)
  have hz2Hi := pow_lt_pow_left₀ hzHi hzPos.le (by decide : (2 : ℕ) ≠ 0)
  have ht2 := pow_lt_pow_left₀ (show (111 / 100 : ℝ) < t - 1 by linarith only [ht.1])
    (by norm_num : (0 : ℝ) ≤ 111 / 100) (by decide : (2 : ℕ) ≠ 0)
  have ht2' := pow_lt_pow_left₀ (show (311 / 100 : ℝ) < 1 + t by linarith only [ht.1])
    (by norm_num : (0 : ℝ) ≤ 311 / 100) (by decide : (2 : ℕ) ≠ 0)
  have hbLo : 1 < b := (pow_lt_pow_iff_left₀ (by norm_num) hb.le (by decide : (2 : ℕ) ≠ 0)).mp
    (by nlinarith only [hb2, hz2Lo, ht2])
  have hdLo : (7 / 4 : ℝ) < d := (pow_lt_pow_iff_left₀ (by norm_num) hd.le (by decide : (2 : ℕ) ≠ 0)).mp
    (by nlinarith only [hd2, hz2Lo, ht2'])
  have hb5 := pow_lt_pow_left₀ hbLo (by norm_num : (0 : ℝ) ≤ 1) (by decide : (5 : ℕ) ≠ 0)
  have hd5 := pow_lt_pow_left₀ hdLo (by norm_num : (0 : ℝ) ≤ 7 / 4) (by decide : (5 : ℕ) ≠ 0)
  have hNumB : (t - 1 - z ^ 2) ^ 2 < (37 / 20 : ℝ) ^ 2 := by
    have hN : (0 : ℝ) ≤ z ^ 2 + 1 - t := by linarith only [hz2Lo, ht.2]
    have hM : z ^ 2 + 1 - t < (37 / 20 : ℝ) := by linarith only [hz2Hi, ht.1]
    have h := pow_lt_pow_left₀ hM hN (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [h]
  have hNumD : (t + 1 + z ^ 2) ^ 2 < (61 / 10 : ℝ) ^ 2 := by
    have hN : (0 : ℝ) ≤ t + 1 + z ^ 2 := by linarith only [ht.1, hz2Lo]
    have hM : t + 1 + z ^ 2 < (61 / 10 : ℝ) := by linarith only [ht.2, hz2Hi]
    exact pow_lt_pow_left₀ hM hN (by decide : (2 : ℕ) ≠ 0)
  have hB : (t - 1 - z ^ 2) ^ 2 / b ^ 5 < (7 / 2 : ℝ) := by
    apply (div_lt_iff₀ (pow_pos hb _)).mpr
    linarith only [hNumB, hb5]
  have hD : (t + 1 + z ^ 2) ^ 2 / d ^ 5 < (23 / 10 : ℝ) := by
    apply (div_lt_iff₀ (pow_pos hd _)).mpr
    linarith only [hNumD, hd5]
  have hZ3 : (5 : ℝ) < z ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1714000 / 1000000) hz.1 3
    linarith only [h]
  have hBase : (z ^ 3)⁻¹ < (1 / 5 : ℝ) := by
    rw [one_div]
    exact (inv_lt_inv₀ (pow_pos hzPos _) (by norm_num)).mpr hZ3
  have hScale : 3 / (2 * z ^ 2) < (53 / 100 : ℝ) := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hz2Lo]
  have hSum0 : 0 ≤ (t - 1 - z ^ 2) ^ 2 / b ^ 5 + (t + 1 + z ^ 2) ^ 2 / d ^ 5 := by positivity
  have hSum : (t - 1 - z ^ 2) ^ 2 / b ^ 5 + (t + 1 + z ^ 2) ^ 2 / d ^ 5 < (29 / 5 : ℝ) := by
    linarith only [hB, hD]
  have hProduct := (mul_le_mul_of_nonneg_right hScale.le hSum0).trans_lt
    (mul_lt_mul_of_pos_left hSum (by norm_num : (0 : ℝ) < 53 / 100))
  unfold centralKiteHessianValue
  linarith only [hBase, hProduct]

/-- Both admissible concave parameter boxes have negative Hessian value. -/
theorem centralKite_hessian_value_neg {z t b d : ℝ} (hz : 0 < z) (hb : 0 < b) (hd : 0 < d)
    (hb2 : 4 * b ^ 2 = z ^ 2 + (1 - t) ^ 2) (hd2 : 4 * d ^ 2 = z ^ 2 + (1 + t) ^ 2)
    (hBox : (z ^ 2 = 3 ∧ t ^ 2 = 4) ∨
      ((1714000 / 1000000 : ℝ) ≤ z ∧ z < 1714001 / 1000000) ∧
        ((211 / 100 : ℝ) < |t| ∧ |t| < 212 / 100)) :
    centralKiteHessianValue z t b d < 0 := by
  have hFlip : centralKiteHessianValue z (-t) d b = centralKiteHessianValue z t b d := by
    unfold centralKiteHessianValue
    ring
  rcases hBox with ⟨hz2, ht2⟩ | ⟨hzBox, htBox⟩
  · have he : t ^ 2 = (2 : ℝ) ^ 2 := by norm_num; exact ht2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | he
    · exact centralKiteHessian_equilateral hz hz2 hb hd hb2 hd2
    · have ht : -t = 2 := by linarith only [he]
      rw [← hFlip, ht]
      exact centralKiteHessian_equilateral hz hz2 hd hb
        (by rw [← ht]; simpa only [sub_neg_eq_add] using hd2)
        (by rw [← ht]; simpa only [← sub_eq_add_neg] using hb2)
  · rcases le_or_gt 0 t with hNonneg | hNeg
    · exact centralKiteHessian_concave_box hb hd hzBox (by simpa only [abs_of_nonneg hNonneg] using htBox) hb2 hd2
    · rw [← hFlip]
      exact centralKiteHessian_concave_box hd hb hzBox (by simpa only [abs_of_neg hNeg] using htBox)
        (by simpa only [sub_neg_eq_add] using hd2) (by simpa only [← sub_eq_add_neg] using hb2)

end SaariVerification
