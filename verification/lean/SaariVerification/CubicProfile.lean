import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
The norm contradiction for a cubic-root finite triangle profile.
The statement starts at the normalized reciprocal coefficients, after the
Newton and Puiseux coefficient equations have been derived.
-/
namespace SaariVerification

open scoped BigOperators

/-- Three equimodular vertices with the cubic-root profile's separation
    force the cubic-to-linear reciprocal ratio to have modulus above 2
    whenever the sum of the reciprocals has modulus above 8. -/
theorem cubic_profile_norm_exclusion (x k : Fin 3 → ℂ) (a : ℂ) (ρ : ℝ)
    (ha : a ≠ 0)
    (hx : ∀ j, ‖x j‖ = ρ)
    (hsep : ∀ i j, i ≠ j → 5 * ρ / 3 < ‖x i - x j‖)
    (hrecip : ∀ j, (k j) ^ 2 * (a - x j) = a)
    (hsum : 8 < ‖∑ j, k j‖) :
    2 * ‖∑ j, k j‖ < ‖∑ j, (k j) ^ 3‖ := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖k j‖)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  let r := ‖k i‖
  have hnorm := norm_sum_le (Finset.univ : Finset (Fin 3)) k
  have hmaxsum : (∑ j, ‖k j‖) ≤ 3 * r := by
    calc
      (∑ j, ‖k j‖) ≤ ∑ _j : Fin 3, r := Finset.sum_le_sum hi
      _ = 3 * r := by simp
  have hr : 2 < r := by linarith only [hsum, hnorm, hmaxsum]
  have hrec (j : Fin 3) : ‖k j‖ ^ 2 * ‖a - x j‖ = ‖a‖ := by
    simpa only [norm_mul, norm_pow] using congrArg norm (hrecip j)
  have hai : 0 < ‖a - x i‖ := by
    by_contra! h
    have hz : ‖a - x i‖ = 0 := le_antisymm h (norm_nonneg _)
    have he := hrec i
    rw [hz, mul_zero, eq_comm, norm_eq_zero] at he
    exact ha he
  have hr4 : 4 < r ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < r + 2 by positivity)]
  have hsmall : 4 * ‖a - x i‖ < ‖a‖ := by
    rw [← hrec i]
    exact mul_lt_mul_of_pos_right hr4 hai
  have htri : ‖a‖ ≤ ‖a - x i‖ + ρ := by
    rw [← hx i]
    simpa using norm_add_le (a - x i) (x i)
  have hdist : ‖a - x i‖ < ρ / 3 := by linarith only [hsmall, htri]
  have habs : ‖a‖ < 4 * ρ / 3 := by linarith only [htri, hdist]
  have hother (j : Fin 3) (hj : j ≠ i) : ‖k j‖ < 1 := by
    have h_triangle : ‖x i - x j‖ ≤ ‖a - x i‖ + ‖a - x j‖ := by
      simpa [add_comm] using norm_sub_le (a - x j) (a - x i)
    have hfar : 4 * ρ / 3 < ‖a - x j‖ := by
      linarith only [hsep i j hj.symm, h_triangle, hdist]
    by_contra h
    have hsq : 1 ≤ ‖k j‖ ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
        (show 0 ≤ ‖k j‖ + 1 by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hsq (norm_nonneg (a - x j))
    rw [one_mul, hrec j] at hmul
    linarith only [hfar, habs, hmul]
  let rest := (Finset.univ : Finset (Fin 3)).erase i
  have hrest_card : rest.card = 2 := by
    simp [rest]
  have hrest_bound (n : ℕ) (hn : n ≠ 0) : ‖∑ j ∈ rest, (k j) ^ n‖ ≤ 2 := by
    calc
      ‖∑ j ∈ rest, (k j) ^ n‖ ≤ ∑ j ∈ rest, ‖(k j) ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ rest, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_pow]
        exact (pow_lt_one₀ (norm_nonneg _) (hother j (Finset.mem_erase.mp hj).1) hn).le
      _ = 2 := by simp [hrest_card]
  have hsplit (n : ℕ) : (∑ j ∈ rest, (k j) ^ n) + (k i) ^ n = ∑ j, (k j) ^ n :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hlinear : ‖∑ j, k j‖ ≤ r + 2 := by
    have he := hsplit 1
    simp only [pow_one] at he
    have hh := norm_add_le (∑ j ∈ rest, k j) (k i)
    rw [he] at hh
    have hb := hrest_bound 1 (by decide)
    simp only [pow_one] at hb
    linarith only [hh, hb]
  have hr₆ : 6 < r := by linarith only [hsum, hlinear]
  have hcubic : r ^ 3 ≤ ‖∑ j, (k j) ^ 3‖ + 2 := by
    have he : (k i) ^ 3 = (∑ j, (k j) ^ 3) - ∑ j ∈ rest, (k j) ^ 3 := by
      linear_combination hsplit 3
    have hh := norm_sub_le (∑ j, (k j) ^ 3) (∑ j ∈ rest, (k j) ^ 3)
    rw [← he, norm_pow] at hh
    linarith only [hh, hrest_bound 3 (by decide)]
  have hgrowth : 2 * (r + 2) + 2 < r ^ 3 := by
    have hsq : 36 < r ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hr₆) (show 0 < r + 6 by positivity)]
    have hm := mul_lt_mul_of_pos_right hsq (show 0 < r by positivity)
    linarith only [hm, hr₆]
  linarith only [hgrowth, hcubic, hlinear]

/-- The physical bounds on K and the reciprocal ratio contradict the
    normalized cubic-root profile. -/
theorem cubic_profile_excluded (x k : Fin 3 → ℂ) (a : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (ha : a ≠ 0) (hx : ∀ j, ‖x j‖ = ρ)
    (hsep : ∀ i j, i ≠ j → ‖x i - x j‖ = Real.sqrt 3 * ρ)
    (hrecip : ∀ j, (k j) ^ 2 * (a - x j) = a)
    (hK : 54 ≤ (3 / 4 : ℝ) * ‖∑ j, k j‖ ^ 2)
    (hratio : ‖∑ j, (k j) ^ 3‖ ≤ (9 / 7 : ℝ) * ‖∑ j, k j‖) : False := by
  have hsep₀ : (5 / 3 : ℝ) < Real.sqrt 3 := by
    have hh : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    by_contra h
    have hb := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ (5 / 3 : ℝ) + Real.sqrt 3 by positivity)
    nlinarith only [hh, hb]
  have hs (i j : Fin 3) (h : i ≠ j) : 5 * ρ / 3 < ‖x i - x j‖ := by
    rw [hsep i j h]
    nlinarith only [mul_lt_mul_of_pos_right hsep₀ hρ]
  have hsum : 8 < ‖∑ j, k j‖ := by
    by_contra h
    have hb := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
      (show 0 ≤ (8 : ℝ) + ‖∑ j, k j‖ by positivity)
    nlinarith only [hK, hb]
  have hbad := cubic_profile_norm_exclusion x k a ρ ha hx hs hrecip hsum
  linarith only [hbad, hratio, hsum]

end SaariVerification
