import Saari.EqualMassDimOne.Local

namespace Saari.EqualMass

/-- Slope parametrization of the exterior distance conic through (1, 1). -/
theorem exterior_conic_slope {K : Type*} [Field K] [CharZero K]
    {c u v : K} (hc : c ≠ 1) (hu : u ≠ 1)
    (hconic : u ^ 2 - 1 = c * (v ^ 2 - 1)) :
    let q := (v - 1) / (u - 1)
    1 - c * q ^ 2 ≠ 0 ∧
      u = (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2) ∧
      v = (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2) := by
  dsimp only
  let q := (v - 1) / (u - 1)
  change 1 - c * q ^ 2 ≠ 0 ∧ _ = _ ∧ _ = _
  have hq : q * (u - 1) = v - 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
  have hv : v = 1 + q * (u - 1) := by linear_combination -hq
  rw [hv] at hconic
  have hlin : (1 - c * q ^ 2) * (u - 1) + 2 * (1 - c * q) = 0 := by
    apply (mul_eq_zero.mp (show (u - 1) * _ = 0 by linear_combination hconic)).resolve_left
    exact sub_ne_zero.mpr hu
  have hd : 1 - c * q ^ 2 ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at hlin
    have hcq := (mul_eq_zero.mp hlin).resolve_left (by norm_num)
    have hq1 : q = 1 := by linear_combination q * hcq - hz
    apply hc
    rw [hq1, mul_one] at hcq
    linear_combination -hcq
  refine ⟨hd, (eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_⟩
  · linear_combination hlin
  · change v * (1 - c * q ^ 2) = 1 + c * q ^ 2 - 2 * q
    rw [hv]
    linear_combination q * hlin

/-- Recover both signed length ratios and exterior coordinates from the three squared distances. -/
theorem exterior_distance_chart {K : Type*} [Field K] [CharZero K]
    {x₁ x₂ x₃ a b l₁ l₂ h : K}
    (hx₁₂ : x₁ ≠ x₂) (hx₃₁ : x₃ ≠ x₁) (hx₃₂ : x₃ ≠ x₂)
    (hh : h ≠ 0) (h₁ : (a - x₁) * b = l₁ ^ 2)
    (h₂ : (a - x₂) * b = l₂ ^ 2) (h₃ : (a - x₃) * b = h ^ 2) :
    let u := l₁ / h
    let v := l₂ / h
    let c := (x₃ - x₁) / (x₃ - x₂)
    let q := (v - 1) / (u - 1)
    u ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧ 1 - c * q ^ 2 ≠ 0 ∧
      u = (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2) ∧
      v = (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2) ∧
      b = h ^ 2 * (u ^ 2 - 1) / (x₃ - x₁) ∧ a = x₃ + h ^ 2 / b := by
  dsimp only
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h₃
    exact pow_ne_zero 2 hh h₃.symm
  have hdiff₁ : (x₃ - x₁) * b = l₁ ^ 2 - h ^ 2 := by linear_combination h₁ - h₃
  have hdiff₂ : (x₃ - x₂) * b = l₂ ^ 2 - h ^ 2 := by linear_combination h₂ - h₃
  have hu : l₁ / h ≠ 1 := by
    intro he
    have he' : l₁ = h := by simpa using (div_eq_iff hh).mp he
    rw [he', sub_self] at hdiff₁
    exact mul_ne_zero (sub_ne_zero.mpr hx₃₁) hb hdiff₁
  have hc : (x₃ - x₁) / (x₃ - x₂) ≠ 1 := by
    intro he
    have he' := (div_eq_iff (sub_ne_zero.mpr hx₃₂)).mp he
    exact hx₁₂ (by linear_combination -he')
  have hconic : (l₁ / h) ^ 2 - 1 =
      ((x₃ - x₁) / (x₃ - x₂)) * ((l₂ / h) ^ 2 - 1) := by
    field_simp [hh, sub_ne_zero.mpr hx₃₂]
    linear_combination -(x₃ - x₂) * hdiff₁ + (x₃ - x₁) * hdiff₂
  obtain ⟨hd, hU, hV⟩ := exterior_conic_slope hc hu hconic
  refine ⟨hu, div_ne_zero (sub_ne_zero.mpr hx₃₁) (sub_ne_zero.mpr hx₃₂),
    hc, hd, hU, hV, ?_, ?_⟩
  · apply (eq_div_iff (sub_ne_zero.mpr hx₃₁)).2
    rw [div_pow, mul_sub (h ^ 2), mul_div_cancel₀ _ (pow_ne_zero 2 hh), mul_one]
    linear_combination hdiff₁
  · apply (sub_eq_iff_eq_add').mp
    exact (eq_div_iff hb).2 h₃

open scoped LaurentSeries

namespace FiniteInertialLaurentModel

/-- Leading exterior distance equation, in the original coordinates before centering. -/
theorem exterior_distance_coeff_zero {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (M : FiniteInertialLaurentModel K) (e : Fin 6) (he : (M.d e).order = 0) :
    ((M.qP (sqDistPair e).2).coeff 0 - (M.qP (sqDistPair e).1).coeff 0) *
      ((M.qM (sqDistPair e).2).coeff 0 - (M.qM (sqDistPair e).1).coeff 0) =
      ((M.d e).coeff 0) ^ 2 := by
  have h := (M.ZL_eq_qP_sub_mul_qM_sub e).symm.trans (M.ZL_eq_d_sq e)
  have h0 := congrArg (fun f : LaurentSeries K => f.coeff 0) h
  have hd : ((0 : ℤ) : WithTop ℤ) ≤ (M.d e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.d_ne_zero e), he]
  have hp := orderTop_sub_ge (M.qP_orderTop_nonneg (sqDistPair e).2)
    (M.qP_orderTop_nonneg (sqDistPair e).1)
  have hm := orderTop_sub_ge (M.qM_orderTop_nonneg (sqDistPair e).2)
    (M.qM_orderTop_nonneg (sqDistPair e).1)
  have hp0 := coeff_mul_at_sum_orderTop hp hm
  have hd0 := coeff_mul_at_sum_orderTop hd hd
  simp only [add_zero] at hp0 hd0
  simpa only [sq, hp0, hd0,
    HahnSeries.coeff_sub] using h0

end FiniteInertialLaurentModel
end Saari.EqualMass
