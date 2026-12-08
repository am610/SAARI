import SaariVerification.InfinityStarGeometry

namespace SaariVerification

/-- Matching cubes and distinct reciprocal coefficients determine the
sum of those coefficients through the quadratic factor of the cubic. -/
private theorem sum_pow_three_of_matching_cubes {K : Type*} [Field K] [CharZero K]
    {a b : K} (h : a ^ 3 = b ^ 3) (hne : a ≠ b) : (a + b) ^ 3 = -(a ^ 3) := by
  have hFactor : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
  have hQ : a ^ 2 + a * b + b ^ 2 = 0 :=
    (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hne)
  have hSquare : (a + b) ^ 2 = a * b := by linear_combination hQ
  linear_combination (a + b) * hSquare + a * hQ

/-- With adjacent maximal poles, the largest vanishing order produces
a nonzero leading force in one circular column. -/
theorem infinity_adjacent_two_poles_force_nonzero {K : Type*} [Field K] [CharZero K]
    (a b c d : K) (hNZ : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hU : a + b + c + d = 0) :
    a ^ 3 ≠ 0 ∨ 2 * b ^ 3 + c ^ 3 ≠ 0 ∨ 2 * b ^ 3 + d ^ 3 ≠ 0 := by
  by_contra! h
  obtain ⟨ha, hc, hd⟩ := h
  have ha₀ : a = 0 := pow_eq_zero ha
  have hSum : c + d = -b := by linear_combination hU - ha₀
  have hCubes : c ^ 3 = d ^ 3 := by linear_combination hc - hd
  have hB : b ^ 3 = 0 := by
    by_cases hEq : c = d
    · have hTwo : b = -2 * c := by linear_combination hU - ha₀ + hEq
      have hSixteen : (15 : K) * c ^ 3 = 0 := by
        rw [hTwo] at hc
        linear_combination -hc
      have hC : c ^ 3 = 0 := (mul_eq_zero.mp hSixteen).resolve_left (by norm_num)
      rw [hTwo, mul_pow, hC, mul_zero]
    · have he := sum_pow_three_of_matching_cubes hCubes hEq
      rw [hSum, show (-b) ^ 3 = -(b ^ 3) by ring] at he
      have hThree : (3 : K) * b ^ 3 = 0 := by linear_combination hc - he
      exact (mul_eq_zero.mp hThree).resolve_left (by norm_num)
  have hC : c = 0 := pow_eq_zero (show c ^ 3 = 0 by linear_combination hc - 2 * hB)
  have hD : d = 0 := pow_eq_zero (show d ^ 3 = 0 by linear_combination hd - 2 * hB)
  exact hNZ.elim (fun h => h ha₀) (fun h => h.elim (fun hb => hb (pow_eq_zero hB))
    (fun h => h.elim (fun hc => hc hC) (fun hd => hd hD)))

/-- The matched forces from the last body in the adjacent two-pole
shape are incompatible with the leading signed potential and squares. -/
theorem infinity_adjacent_two_poles_matching_false {K : Type*} [Field K] [CharZero K]
    (b c d : K) (hNZ : c ≠ 0) (hU : b + c + d = 0) (hMatch : c ^ 3 = d ^ 3)
    (hSquares : b ≠ 0 → (b⁻¹) ^ 2 = 2 * ((c⁻¹) ^ 2 + (d⁻¹) ^ 2)) : False := by
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 3 ≠ 0)] at hMatch
    exact hNZ (pow_eq_zero hMatch)
  have hb : b ≠ 0 := by
    intro hb
    have hd' : d = -c := by linear_combination hU - hb
    rw [hd'] at hMatch
    have he : (2 : K) * c ^ 3 = 0 := by linear_combination hMatch
    exact hNZ (pow_eq_zero ((mul_eq_zero.mp he).resolve_left (by norm_num)))
  have he := hSquares hb
  have hClear : c ^ 2 * d ^ 2 - 2 * b ^ 2 * (c ^ 2 + d ^ 2) = 0 := by
    field_simp [hb, hNZ, hd] at he
    linear_combination he
  by_cases hEq : c = d
  · have hB : b = -2 * c := by linear_combination hU + hEq
    rw [← hEq, hB] at hClear
    have hCoeff : (15 : K) * c ^ 4 = 0 := by linear_combination -hClear
    exact hNZ (pow_eq_zero ((mul_eq_zero.mp hCoeff).resolve_left (by norm_num)))
  · have hFactor : (c - d) * (c ^ 2 + c * d + d ^ 2) = 0 := by linear_combination hMatch
    have hQ := (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hEq)
    have hB : b ^ 2 = c * d := by linear_combination (b - c - d) * hU + hQ
    rw [hB] at hClear
    have hCoeff : (3 : K) * (c * d) ^ 2 = 0 := by linear_combination hClear + 2 * (c * d) * hQ
    exact (pow_ne_zero 2 (mul_ne_zero hNZ hd)) ((mul_eq_zero.mp hCoeff).resolve_left (by norm_num))

/-- Four reciprocal coefficients with a common cube and zero sum all vanish. -/
theorem infinity_complementary_two_poles_common_cube_false {K : Type*} [Field K] [CharZero K]
    (a b c d : K) (ha : a ≠ 0) (hU : a + b + c + d = 0)
    (hab : a ^ 3 = b ^ 3) (hac : a ^ 3 = c ^ 3) (had : a ^ 3 = d ^ 3) : False := by
  have hPair (u v : K) (huv : u ^ 3 = v ^ 3) :
      (u + v) ^ 3 = 8 * u ^ 3 ∨ (u + v) ^ 3 = -(u ^ 3) := by
    by_cases he : u = v
    · left
      rw [← he]
      ring
    · exact Or.inr (sum_pow_three_of_matching_cubes huv he)
  have hSum : c + d = -(a + b) := by linear_combination hU
  have hOpp : (c + d) ^ 3 = -((a + b) ^ 3) := by rw [hSum]; ring
  have hC := hPair c d (hac.symm.trans had)
  rw [← hac] at hC
  rcases hPair a b hab with hAB | hAB <;> rcases hC with hCD | hCD
  · have h : (16 : K) * a ^ 3 = 0 := by linear_combination hOpp - hAB - hCD
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha) h
  · have h : (7 : K) * a ^ 3 = 0 := by linear_combination hOpp - hAB - hCD
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha) h
  · have h : (7 : K) * a ^ 3 = 0 := by linear_combination hOpp - hAB - hCD
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha) h
  · have h : (-2 : K) * a ^ 3 = 0 := by linear_combination hOpp - hAB - hCD
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha) h

end SaariVerification
