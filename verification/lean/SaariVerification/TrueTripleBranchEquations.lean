import SaariVerification.TrueTripleReplaySeed

namespace SaariVerification.TrueTripleCoefficientTable.CartesianSeed

variable {K : Type*} [Field K] [CharZero K]

/-- In either mixed-sign case the first three nontrivial inertia
coefficients force a nonzero second mode and one of three exterior branches. -/
theorem mixed_sign_branches (A : CartesianSeed K) (σ c : K) (hσ : σ ≠ 0) (hc : c ≠ 0)
    (hω : A.omega ^ 2 + A.omega + 1 = 0) (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (h₆ : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond - (2 / 27 : K) * σ = 0)
    (h₈ : A.alongFirst * A.alongSecond = c * A.offsetX) (h₁₁ : A.spin * A.offsetY = 0) :
    A.alongSecond ≠ 0 ∧
    A.alongSecond = ((3 / 4 : K) * A.spin ^ 2 - (2 / 27 : K) * σ) / (3 + (2 * A.omega + 1)) ∧
    A.alongFirst = c * A.offsetX / A.alongSecond ∧
    (A.spin = 0 ∨ A.offsetX = 1 ∧ A.offsetY = 0 ∨ A.offsetX = -1 ∧ A.offsetY = 0) := by
  have hRoot : 3 + (2 * A.omega + 1) ≠ 0 := by
    intro h
    have hω' : A.omega = -2 := by linear_combination h / 2
    rw [hω'] at hω
    norm_num at hω
  have hQ : A.alongSecond ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_eq_mul] at h₈
    have hx := h₈.resolve_left hc
    have hSpin : A.spin ≠ 0 := by
      intro hs
      rw [h, hs, zero_pow (by decide), mul_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h₆
      exact hσ ((mul_eq_zero.mp h₆).resolve_left (by norm_num))
    have hy := (mul_eq_zero.mp h₁₁).resolve_left hSpin
    rw [hx, hy] at hUnit
    norm_num at hUnit
  refine ⟨hQ, (eq_div_iff hRoot).mpr (by linear_combination -h₆), (eq_div_iff hQ).mpr h₈, ?_⟩
  rcases mul_eq_zero.mp h₁₁ with hs | hy
  · exact Or.inl hs
  · have hx : (A.offsetX - 1) * (A.offsetX + 1) = 0 := by
      rw [hy, zero_pow (by decide), add_zero] at hUnit
      linear_combination hUnit
    rcases mul_eq_zero.mp hx with ht | ht
    · exact Or.inr (Or.inl ⟨sub_eq_zero.mp ht, hy⟩)
    · exact Or.inr (Or.inr ⟨eq_neg_of_add_eq_zero_left ht, hy⟩)

/-- In the uniform zero-second-mode branch the twelfth and fifteenth
inertia equations contradict the unit exterior square. -/
theorem uniform_zero_mode_false (A : CartesianSeed K) (hSpin : A.spin ≠ 0)
    (hUnit : A.offsetX ^ 2 + A.offsetY ^ 2 = 1)
    (h₁₂ : A.offsetX * (5 * A.offsetX ^ 2 - 3) = 0)
    (h₁₅ : A.spin * A.offsetY * (5 * A.offsetX ^ 2 - 1) = 0) : False := by
  have hy : A.offsetY ≠ 0 := by
    intro hy
    rw [hy, zero_pow (by decide), add_zero] at hUnit
    rw [hUnit] at h₁₂
    have hx : A.offsetX = 0 := (mul_eq_zero.mp h₁₂).resolve_right (by norm_num)
    rw [hx] at hUnit
    norm_num at hUnit
  have he := (mul_eq_zero.mp h₁₅).resolve_left (mul_ne_zero hSpin hy)
  rcases mul_eq_zero.mp h₁₂ with hx | hx
  · rw [hx] at he
    norm_num at he
  · have h : (2 : K) = 0 := by linear_combination he - hx
    exact two_ne_zero h

/-- At uniform signs the free-mode product splits the calculation into
the zero-second-mode branch and the branch with the first mode zero. -/
theorem uniform_sign_modes (A : CartesianSeed K) (s : K) (hs : s ≠ 0)
    (hω : A.omega ^ 2 + A.omega + 1 = 0)
    (h₆ : (3 / 4 : K) * A.spin ^ 2 - (3 + (2 * A.omega + 1)) * A.alongSecond - (2 / 9 : K) * s = 0)
    (h₈ : A.alongFirst * A.alongSecond = 0) :
    (A.alongSecond = 0 ∧ A.spin ^ 2 = (8 / 27 : K) * s ∧ A.spin ≠ 0) ∨
    (A.alongFirst = 0 ∧ A.alongSecond = ((3 / 4 : K) * A.spin ^ 2 - (2 / 9 : K) * s) / (3 + (2 * A.omega + 1))) := by
  by_cases hQ : A.alongSecond = 0
  · rw [hQ, mul_zero, sub_zero] at h₆
    have h : A.spin ^ 2 = (8 / 27 : K) * s := by linear_combination (4 / 3 : K) * h₆
    have hSpin : A.spin ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
      exact (mul_ne_zero (by norm_num : (8 / 27 : K) ≠ 0) hs) h.symm
    exact Or.inl ⟨hQ, h, hSpin⟩
  · have hRoot : 3 + (2 * A.omega + 1) ≠ 0 := by
      intro h
      have hω' : A.omega = -2 := by linear_combination h / 2
      rw [hω'] at hω
      norm_num at hω
    exact Or.inr ⟨(mul_eq_zero.mp h₈).resolve_right hQ, (eq_div_iff hRoot).mpr (by linear_combination -h₆)⟩

end SaariVerification.TrueTripleCoefficientTable.CartesianSeed
