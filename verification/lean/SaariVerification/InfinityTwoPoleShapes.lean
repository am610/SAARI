import SaariVerification.InfinityTwoPoleCoefficients

namespace SaariVerification

open scoped BigOperators

private theorem adjacent_leading_shape_of_shared_column {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hI : ∑ i, x i * y i = 0)
    (h01 : (x 0 - x 1) * (y 0 - y 1) ≠ 0)
    (h03 : (x 0 - x 3) * (y 0 - y 3) = 0) (hy₂ : y 2 = y 1) (hy₃ : y 3 = y 1) :
    ∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ x = ![0, p, -p, 0] ∧ y = ![-3 * w, w, w, w] := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hx hy hI
  change x 0 + (x 1 + (x 2 + x 3)) = 0 at hx
  change y 0 + (y 1 + (y 2 + y 3)) = 0 at hy
  change x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3)) = 0 at hI
  have hY₀ : y 0 = -3 * y 1 := by rw [hy₂, hy₃] at hy; linear_combination hy
  have hW : y 1 ≠ 0 := by
    intro h
    exact (right_ne_zero_of_mul h01) (by rw [hY₀, h, mul_zero, sub_zero])
  have hX₃ : x 0 = x 3 := sub_eq_zero.mp <|
    (mul_eq_zero.mp h03).resolve_right (by rw [hy₃]; exact right_ne_zero_of_mul h01)
  have hX₀ : x 0 = 0 := by
    rw [hY₀, hy₂, hy₃] at hI
    have he : (4 * y 1) * x 0 = 0 := by linear_combination y 1 * hx - hI
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hW)
  have hX₁ : x 1 ≠ 0 := by simpa only [hX₀, zero_sub, neg_ne_zero] using left_ne_zero_of_mul h01
  have hX₂ : x 2 = -x 1 := by linear_combination hx - 2 * hX₀ + hX₃
  refine ⟨x 1, y 1, hX₁, hW, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact hX₀
    · rfl
    · exact hX₂
    · exact hX₃.symm.trans hX₀
  · funext i
    fin_cases i
    · exact hY₀
    · rfl
    · exact hy₂
    · exact hy₃

/-- Two adjacent leading pole edges determine both centered circular
columns up to exchange and nonzero scalar factors. -/
theorem infinity_adjacent_two_poles_leading_shape {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hI : ∑ i, x i * y i = 0)
    (h01 : (x 0 - x 1) * (y 0 - y 1) ≠ 0)
    (h03 : (x 0 - x 3) * (y 0 - y 3) = 0)
    (h12 : (x 1 - x 2) * (y 1 - y 2) = 0)
    (h13 : (x 1 - x 3) * (y 1 - y 3) = 0)
    (h23 : (x 2 - x 3) * (y 2 - y 3) = 0) :
    (∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ x = ![0, p, -p, 0] ∧ y = ![-3 * w, w, w, w]) ∨
    (∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ y = ![0, p, -p, 0] ∧ x = ![-3 * w, w, w, w]) := by
  by_cases h₂ : x 2 = x 1
  · by_cases h₃ : x 3 = x 1
    · exact Or.inr (adjacent_leading_shape_of_shared_column y x hy hx
        (by simpa only [mul_comm] using hI) (by simpa only [mul_comm] using h01)
        (by simpa only [mul_comm] using h03) h₂ h₃)
    · have hy₃ := (sub_eq_zero.mp ((mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr (Ne.symm h₃)))).symm
      have hNe : x 2 ≠ x 3 := by simpa only [h₂] using Ne.symm h₃
      have hy₂ := (sub_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left (sub_ne_zero.mpr hNe))).trans hy₃
      exact Or.inl (adjacent_leading_shape_of_shared_column x y hx hy hI h01 h03 hy₂ hy₃)
  · have hy₂ := (sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr (Ne.symm h₂)))).symm
    have hy₃ : y 3 = y 1 := by
      by_cases h₃ : x 3 = x 1
      · have hNe : x 2 ≠ x 3 := by simpa only [h₃] using h₂
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left (sub_ne_zero.mpr hNe))).symm.trans hy₂
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr (Ne.symm h₃)))).symm
    exact Or.inl (adjacent_leading_shape_of_shared_column x y hx hy hI h01 h03 hy₂ hy₃)

private theorem complementary_leading_shape_of_matching_column {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h01 : (x 0 - x 1) * (y 0 - y 1) ≠ 0) (h23 : (x 2 - x 3) * (y 2 - y 3) ≠ 0)
    (h03 : (x 0 - x 3) * (y 0 - y 3) = 0) (h12 : (x 1 - x 2) * (y 1 - y 2) = 0)
    (h13 : (x 1 - x 3) * (y 1 - y 3) = 0) (hx₂ : x 0 = x 2) :
    ∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ x = ![p, -p, p, -p] ∧ y = ![w, -w, -w, w] := by
  have hX₀₁ := sub_ne_zero.mp (left_ne_zero_of_mul h01)
  have hY₀₁ := sub_ne_zero.mp (right_ne_zero_of_mul h01)
  have hX₂₃ := sub_ne_zero.mp (left_ne_zero_of_mul h23)
  have hX₀₃ : x 0 ≠ x 3 := by simpa only [hx₂] using hX₂₃
  have hX₁₂ : x 1 ≠ x 2 := by simpa only [← hx₂] using hX₀₁.symm
  have hy₃ : y 0 = y 3 := sub_eq_zero.mp ((mul_eq_zero.mp h03).resolve_left (sub_ne_zero.mpr hX₀₃))
  have hy₂ : y 1 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hX₁₂))
  have hY₁₃ : y 1 ≠ y 3 := by simpa only [← hy₃] using hY₀₁.symm
  have hx₃ : x 1 = x 3 := sub_eq_zero.mp ((mul_eq_zero.mp h13).resolve_right (sub_ne_zero.mpr hY₁₃))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hx hy
  change x 0 + (x 1 + (x 2 + x 3)) = 0 at hx
  change y 0 + (y 1 + (y 2 + y 3)) = 0 at hy
  rw [← hx₂, ← hx₃] at hx
  rw [← hy₂, ← hy₃] at hy
  have hx₁ : x 1 = -x 0 := by linear_combination (1 / 2 : K) * hx
  have hy₁ : y 1 = -y 0 := by linear_combination (1 / 2 : K) * hy
  have hp : x 0 ≠ 0 := fun h => hX₀₁ (by rw [hx₁, h, neg_zero])
  have hw : y 0 ≠ 0 := fun h => hY₀₁ (by rw [hy₁, h, neg_zero])
  refine ⟨x 0, y 0, hp, hw, ?_, ?_⟩
  · funext i
    fin_cases i
    · rfl
    · exact hx₁
    · exact hx₂.symm
    · exact hx₃.symm.trans hx₁
  · funext i
    fin_cases i
    · rfl
    · exact hy₁
    · exact hy₂.symm.trans hy₁
    · exact hy₃.symm

/-- Two complementary leading poles give the two circular matchings
of the four labels, up to exchange and nonzero scalar factors. -/
theorem infinity_complementary_two_poles_leading_shape {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h01 : (x 0 - x 1) * (y 0 - y 1) ≠ 0) (h23 : (x 2 - x 3) * (y 2 - y 3) ≠ 0)
    (h02 : (x 0 - x 2) * (y 0 - y 2) = 0) (h03 : (x 0 - x 3) * (y 0 - y 3) = 0)
    (h12 : (x 1 - x 2) * (y 1 - y 2) = 0) (h13 : (x 1 - x 3) * (y 1 - y 3) = 0) :
    (∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ x = ![p, -p, p, -p] ∧ y = ![w, -w, -w, w]) ∨
    (∃ p w : K, p ≠ 0 ∧ w ≠ 0 ∧ y = ![p, -p, p, -p] ∧ x = ![w, -w, -w, w]) := by
  rcases mul_eq_zero.mp h02 with h | h
  · exact Or.inl (complementary_leading_shape_of_matching_column x y hx hy h01 h23 h03 h12 h13 (sub_eq_zero.mp h))
  · exact Or.inr (complementary_leading_shape_of_matching_column y x hy hx
      (by simpa only [mul_comm] using h01) (by simpa only [mul_comm] using h23)
      (by simpa only [mul_comm] using h03) (by simpa only [mul_comm] using h12)
      (by simpa only [mul_comm] using h13) (sub_eq_zero.mp h))

end SaariVerification
