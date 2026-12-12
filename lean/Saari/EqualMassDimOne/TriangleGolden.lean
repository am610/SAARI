import Saari.EqualMassDimOne.TriangleGauge6

/-!
# Equal-Mass: the golden profile in the elimination gauge (`0 sorry`)

For a nontrue triangle in the golden-ratio profile (`ntZ1 = (-1-α) ntZ3`,
`ntZ2 = α ntZ3`, `W = 0`), the gauge with `x = ntX1`, `z = ntZ3` turns the
initial datum into exactly `goldenInit α`.
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

section Algebra

variable {K : Type*} [Field K] [CharZero K]

lemma col_eq_centered (V : Fin 3 → K) (d0 d1 : K) (hs : V 0 + V 1 + V 2 = 0)
    (h0 : V 1 - V 0 = d0) (h1 : V 2 - V 1 = d1) : V = centeredCol d0 d1 := by
  funext i
  fin_cases i
  · show V 0 = (-2*d0 - d1)/3
    linear_combination (1/3)*hs - (2/3)*h0 - (1/3)*h1
  · show V 1 = (d0 - d1)/3
    linear_combination (1/3)*hs + (1/3)*h0 - (1/3)*h1
  · show V 2 = (d0 + 2*d1)/3
    linear_combination (1/3)*hs + (1/3)*h0 + (2/3)*h1

/-- In the golden profile the second plus difference is `α` times the first. -/
theorem golden_dX_ratio (α w a b c y1 y2 y3 : K) (hP : α^2 - α - 1 = 0) (_hw : w ≠ 0)
    (hsx : a + b + c = 0) (hsy : y1 + y2 + y3 = 0)
    (h1 : a * y1 * ((-1-α)*w)^2 = 1) (h2 : b * y2 * (α*w)^2 = 1)
    (h3 : c * y3 * w^2 = 1) (hW : y1 * b - a * y2 = 0) : b = α * a := by
  have hα0 := golden_alpha_ne_zero α hP
  have ha : a ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have key : (b*α)^2 - (a*(1+α))^2 = 0 := by
    linear_combination (a*b*α^2*(1+α)^2*w^2) * hW - (b^2*α^2) * h1 + (a^2*(1+α)^2) * h2
  have hfac : (b*α - a*(1+α)) * (b*α + a*(1+α)) = 0 := by linear_combination key
  rcases mul_eq_zero.mp hfac with hA | hB
  · have : α * (b - α*a) = 0 := by linear_combination hA - a * hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα0)
  · exfalso
    have hb' : b = -α*a := by
      have : α * (b + α*a) = 0 := by linear_combination hB + a * hP
      have := (mul_eq_zero.mp this).resolve_left hα0
      linear_combination this
    have hc' : c = (α-1)*a := by linear_combination hsx - hb'
    have e1 : a*w^2*y1*((1+α)^2) = 1 := by linear_combination h1
    have e2 : a*w^2*y2*(-α^3) = 1 := by rw [hb'] at h2; linear_combination h2
    have e3 : a*w^2*y3*(α-1) = 1 := by rw [hc'] at h3; linear_combination h3
    have ht : a*w^2*(y1+y2+y3) = 0 := by rw [hsy]; ring
    have key2 : α^3*(α-1) - (1+α)^2*(α-1) + (1+α)^2*α^3 = 0 := by
      linear_combination ((1+α)^2*α^3*(α-1)) * ht - (α^3*(α-1)) * e1
        + ((1+α)^2*(α-1)) * e2 - ((1+α)^2*α^3) * e3
    have h12 : 12*α + 8 = 0 := by
      linear_combination key2 - (α^3 + 4*α^2 + 4*α + 7) * hP
    have hα : α = -2/3 := by linear_combination h12 / 12
    rw [hα] at hP
    norm_num at hP

/-- The golden initial datum is the gauge image of any datum with the golden
reciprocal ratios, centered columns, and `dX = x (1, α, ·)`. -/
theorem TriInit.gauge_eq_golden (I : TriInit K) (x z α : K) (hx : x ≠ 0) (hz : z ≠ 0)
    (hP : α^2 - α - 1 = 0)
    (hz1 : I.z1 = (-1-α)*z) (hz2 : I.z2 = α*z) (hz3 : I.z3 = z)
    (hsx : I.X0 0 + I.X0 1 + I.X0 2 = 0) (hsy : I.Y0 0 + I.Y0 1 + I.Y0 2 = 0)
    (hdx0 : I.dX 0 = x) (hdx1 : I.dX 1 = α * x)
    (hzS : ∀ e, (I.zOf e)^2 * I.S0 e = 1) :
    I.gauge x z = goldenInit α := by
  have hα0 := golden_alpha_ne_zero α hP
  have hX0 : I.X0 1 - I.X0 0 = x := hdx0
  have hX1 : I.X0 2 - I.X0 1 = α * x := hdx1
  have hdx2 : I.dX 2 = -(x + α*x) := by
    show I.X0 0 - I.X0 2 = _
    linear_combination -hX0 - hX1
  have e0 := hzS 0
  have e1 := hzS 1
  have e2 := hzS 2
  have hS0 : ∀ e, I.S0 e = I.dX e * I.dY e := fun e => rfl
  have hz0 : I.zOf 0 = (-1-α)*z := hz1
  have hzo1 : I.zOf 1 = α*z := hz2
  have hzo2 : I.zOf 2 = z := hz3
  rw [hz0, hS0, hdx0] at e0
  rw [hzo1, hS0, hdx1] at e1
  rw [hzo2, hS0, hdx2] at e2
  have hy0 : x * z^2 * I.dY 0 = 5 - 3*α := by
    have hA : (1+α)^2 * (x*z^2*I.dY 0) = 1 := by linear_combination e0
    linear_combination (5-3*α) * hA - (x*z^2*I.dY 0) * golden_sq α hP
  have hy1 : x * z^2 * I.dY 1 = 2*α - 3 := by
    have hA : α^3 * (x*z^2*I.dY 1) = 1 := by linear_combination e1
    linear_combination (2*α-3) * hA - (x*z^2*I.dY 1) * (2*α^2-α+1) * hP
  have hxz : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  simp only [TriInit.gauge, goldenInit, TriInit.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hz1]; field_simp
  · rw [hz2]; field_simp
  · rw [hz3]; field_simp
  · refine col_eq_centered (fun i => x⁻¹ * I.X0 i) 1 α ?_ ?_ ?_
    · show x⁻¹ * I.X0 0 + x⁻¹ * I.X0 1 + x⁻¹ * I.X0 2 = 0
      rw [← mul_add, ← mul_add, hsx, mul_zero]
    · show x⁻¹ * I.X0 1 - x⁻¹ * I.X0 0 = 1
      rw [← mul_sub, hX0, hxz]
    · show x⁻¹ * I.X0 2 - x⁻¹ * I.X0 1 = α
      rw [← mul_sub, hX1]; field_simp
  · refine col_eq_centered (fun i => (x * z^2) * I.Y0 i) (5 - 3*α) (2*α - 3) ?_ ?_ ?_
    · show x * z^2 * I.Y0 0 + x * z^2 * I.Y0 1 + x * z^2 * I.Y0 2 = 0
      rw [← mul_add, ← mul_add, hsy, mul_zero]
    · show x * z^2 * I.Y0 1 - x * z^2 * I.Y0 0 = 5 - 3*α
      rw [← mul_sub]; exact hy0
    · show x * z^2 * I.Y0 2 - x * z^2 * I.Y0 1 = 2*α - 3
      rw [← mul_sub]; exact hy1

end Algebra

section Model

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

theorem triInitOf_dX_zero (N : FiniteInertialLaurentModel K) :
    (triInitOf N).dX 0 = N.ntX1 := by
  show triangleInternalCoeff N.qP 1 0 - triangleInternalCoeff N.qP 0 0 = N.ntX1
  rw [show N.ntX1 = (N.qP 1 - N.qP 0).coeff 0 from rfl, HahnSeries.coeff_sub]
  show _ = (N.qP 1).coeff 0 - (N.qP 0).coeff 0
  simp only [triangleInternalCoeff]
  push_cast
  ring

theorem triInitOf_dX_one (N : FiniteInertialLaurentModel K) :
    (triInitOf N).dX 1 = N.ntX2 := by
  show triangleInternalCoeff N.qP 2 0 - triangleInternalCoeff N.qP 1 0 = N.ntX2
  rw [show N.ntX2 = (N.qP 2 - N.qP 1).coeff 0 from rfl, HahnSeries.coeff_sub]
  show _ = (N.qP 2).coeff 0 - (N.qP 1).coeff 0
  simp only [triangleInternalCoeff]
  push_cast
  ring

theorem triInitOf_X0_sum (N : FiniteInertialLaurentModel K) :
    (triInitOf N).X0 0 + (triInitOf N).X0 1 + (triInitOf N).X0 2 = 0 := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff (0:ℤ)) N.sum_qP_eq_zero
  rw [Fin.sum_univ_four] at h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at h
  show triangleInternalCoeff N.qP 0 0 + triangleInternalCoeff N.qP 1 0
    + triangleInternalCoeff N.qP 2 0 = 0
  simp only [triangleInternalCoeff]
  push_cast
  linear_combination h

theorem triInitOf_Y0_sum (N : FiniteInertialLaurentModel K) :
    (triInitOf N).Y0 0 + (triInitOf N).Y0 1 + (triInitOf N).Y0 2 = 0 := by
  have h := congrArg (fun f : LaurentSeries K => f.coeff (2:ℤ)) N.sum_qM_eq_zero
  rw [Fin.sum_univ_four] at h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at h
  show triangleInternalCoeff N.qM 0 2 + triangleInternalCoeff N.qM 1 2
    + triangleInternalCoeff N.qM 2 2 = 0
  simp only [triangleInternalCoeff]
  push_cast
  linear_combination h

/-- **Golden profile in the script gauge:** with `x = ntX1`, `z = ntZ3` the gauge
image of the model's initial datum is exactly `goldenInit α`. -/
theorem IsNontrueTriangle.golden_gauge {N : FiniteInertialLaurentModel K}
    (hN : N.IsNontrueTriangle) {α : K} (hP : α^2 - α - 1 = 0)
    (hz1 : N.ntZ1 = (-1-α) * N.ntZ3) (hz2 : N.ntZ2 = α * N.ntZ3)
    (hW : N.ntY1 * N.ntX2 - N.ntX1 * N.ntY2 = 0) :
    (triInitOf N).gauge N.ntX1 N.ntZ3 = goldenInit α := by
  obtain ⟨hsx, hsy, -, hp1, hp2, hp3, -⟩ := hN.leading_relations
  obtain ⟨hx1, -, -, -, -, -, -, -, hzn3⟩ := hN.leading_nonzero
  have hb : N.ntX2 = α * N.ntX1 := by
    refine golden_dX_ratio α N.ntZ3 N.ntX1 N.ntX2 N.ntX3 N.ntY1 N.ntY2 N.ntY3 hP hzn3
      hsx hsy ?_ ?_ ?_ hW
    · rw [hz1] at hp1; exact hp1
    · rw [hz2] at hp2; exact hp2
    · exact hp3
  refine TriInit.gauge_eq_golden (triInitOf N) N.ntX1 N.ntZ3 α hx1 hzn3 hP hz1 hz2 rfl
    (triInitOf_X0_sum N) (triInitOf_Y0_sum N) (triInitOf_dX_zero N) ?_
    (fun e => triJet_hzS0 hN e)
  rw [triInitOf_dX_one, hb]

end Model

end FiniteInertialLaurentModel
end Saari.EqualMass
