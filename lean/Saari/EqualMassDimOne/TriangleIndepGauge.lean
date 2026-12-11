import Saari.EqualMassDimOne.TriangleGolden

/-!
# Equal-Mass: the independent profile in the elimination gauge (`0 sorry`)

For a nontrue triangle in the independent profile (`ntZ2 = a ntZ1`,
`ntZ3 = (-1-a) ntZ1`, `ntY_i = cy z_i^3 (z_j^3 - z_k^3)`), the gauge with
`x = ntX1`, `z = ntZ1` turns the initial datum into exactly `indepInit a`.
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

section Algebra

variable {K : Type*} [Field K] [CharZero K]

theorem TriInit.gauge_eq_indep (I : TriInit K) (x z a c : K) (hx : x ≠ 0) (hz : z ≠ 0)
    (hz1 : I.z1 = z) (hz2 : I.z2 = a * z) (hz3 : I.z3 = (-1-a) * z)
    (hsx : I.X0 0 + I.X0 1 + I.X0 2 = 0) (hsy : I.Y0 0 + I.Y0 1 + I.Y0 2 = 0)
    (hdx0 : I.dX 0 = x) (hdY : ∀ e, I.dY e = c * indepRawDy a e)
    (hraw : ∀ e, indepRawDy a e ≠ 0) (hzne : ∀ e, indepZ a e ≠ 0)
    (hzS : ∀ e, (I.zOf e)^2 * I.S0 e = 1) :
    I.gauge x z = indepInit a := by
  have hS0 : ∀ e, I.S0 e = I.dX e * I.dY e := fun e => rfl
  have hz0 : I.zOf 0 = z := hz1
  have hK : x * z^2 * c * indepRawDy a 0 = 1 := by
    have h := hzS 0
    rw [hz0, hS0, hdx0, hdY 0] at h
    linear_combination h
  have hJz : ∀ e, (I.gauge x z).zOf e = indepZ a e := by
    intro e
    rw [TriInit.gauge_zOf]
    have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
      (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
    · show z⁻¹ * I.z1 = 1
      rw [hz1, hzz]
    · show z⁻¹ * I.z2 = a
      rw [hz2]; field_simp
    · show z⁻¹ * I.z3 = -1 - a
      rw [hz3]; field_simp
  have hJY : ∀ e, (I.gauge x z).dY e = indepDy a e := by
    intro e
    rw [TriInit.gauge_dY, hdY e]
    unfold indepDy
    rw [eq_div_iff (hraw 0)]
    linear_combination (indepRawDy a e) * hK
  have hJS : ∀ e, ((I.gauge x z).zOf e)^2 * (I.gauge x z).S0 e = 1 := by
    intro e
    rw [TriInit.gauge_zOf, TriInit.gauge_S0 _ _ _ hx]
    have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    calc (z⁻¹ * I.zOf e)^2 * (z^2 * I.S0 e)
        = (z⁻¹ * z)^2 * (I.zOf e ^ 2 * I.S0 e) := by ring
      _ = 1 := by rw [h1, hzS e]; norm_num
  have hJX : ∀ e, (I.gauge x z).dX e = indepDx a e := by
    intro e
    have h := hJS e
    have hSJ : (I.gauge x z).S0 e = (I.gauge x z).dX e * (I.gauge x z).dY e := rfl
    rw [hJz e, hSJ, hJY e] at h
    have hze := hzne e
    have hre := hraw e
    have hr0 := hraw 0
    unfold indepDx
    unfold indepDy at h
    field_simp at h ⊢
    linear_combination h
  simp only [TriInit.gauge, indepInit, TriInit.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hz1]; field_simp
  · rw [hz2]; field_simp
  · rw [hz3]; field_simp
  · refine col_eq_centered (fun i => x⁻¹ * I.X0 i) (indepDx a 0) (indepDx a 1) ?_ ?_ ?_
    · show x⁻¹ * I.X0 0 + x⁻¹ * I.X0 1 + x⁻¹ * I.X0 2 = 0
      rw [← mul_add, ← mul_add, hsx, mul_zero]
    · rw [← hJX 0]
      rfl
    · rw [← hJX 1]
      rfl
  · refine col_eq_centered (fun i => (x * z^2) * I.Y0 i) (indepDy a 0) (indepDy a 1) ?_ ?_ ?_
    · show x * z^2 * I.Y0 0 + x * z^2 * I.Y0 1 + x * z^2 * I.Y0 2 = 0
      rw [← mul_add, ← mul_add, hsy, mul_zero]
    · rw [← hJY 0]
      rfl
    · rw [← hJY 1]
      rfl

end Algebra

section Model

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- **Independent profile in the script gauge:** with `x = ntX1`, `z = ntZ1` the gauge
image of the model's initial datum is exactly `indepInit a`. -/
theorem IsNontrueTriangle.indep_gauge {N : FiniteInertialLaurentModel K}
    (hN : N.IsNontrueTriangle) {a cy : K}
    (hz2 : N.ntZ2 = a * N.ntZ1) (hz3 : N.ntZ3 = (-1-a) * N.ntZ1)
    (hy1 : N.ntY1 = cy * N.ntZ1 ^ 3 * (N.ntZ2 ^ 3 - N.ntZ3 ^ 3))
    (hy2 : N.ntY2 = cy * N.ntZ2 ^ 3 * (N.ntZ3 ^ 3 - N.ntZ1 ^ 3))
    (hy3 : N.ntY3 = cy * N.ntZ3 ^ 3 * (N.ntZ1 ^ 3 - N.ntZ2 ^ 3)) :
    (triInitOf N).gauge N.ntX1 N.ntZ1 = indepInit a := by
  obtain ⟨hsx, hsy, -⟩ := hN.leading_relations
  obtain ⟨hx1, -, -, hY1, hY2, hY3, hzn1, hzn2, hzn3⟩ := hN.leading_nonzero
  have hdY : ∀ e, (triInitOf N).dY e = (cy * N.ntZ1 ^ 6) * indepRawDy a e := by
    intro e
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
      (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
    · rw [triInitOf_dY_zero, hy1, hz2, hz3]
      show _ = _ * (a^3 - (-1-a)^3)
      ring
    · rw [triInitOf_dY_one, hy2, hz2, hz3]
      show _ = _ * (a^3 * ((-1-a)^3 - 1))
      ring
    · rw [triInitOf_dY_two, hy3, hz2, hz3]
      show _ = _ * ((-1-a)^3 * (1 - a^3))
      ring
  have hcz : cy * N.ntZ1 ^ 6 ≠ 0 := by
    intro h
    apply hY1
    rw [hy1, hz2, hz3]
    linear_combination (a^3 - (-1-a)^3) * h
  have hraw : ∀ e, indepRawDy a e ≠ 0 := by
    intro e h
    have hd := hdY e
    rw [h, mul_zero] at hd
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
      (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
    · rw [triInitOf_dY_zero] at hd; exact hY1 hd
    · rw [triInitOf_dY_one] at hd; exact hY2 hd
    · rw [triInitOf_dY_two] at hd; exact hY3 hd
  have hzne : ∀ e, indepZ a e ≠ 0 := by
    intro e
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 from
      (by decide : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2) e) with rfl | rfl | rfl
    · exact one_ne_zero
    · intro h
      apply hzn2
      rw [hz2]
      have : a = 0 := h
      rw [this, zero_mul]
    · intro h
      apply hzn3
      rw [hz3]
      have : -1 - a = 0 := h
      rw [this, zero_mul]
  exact TriInit.gauge_eq_indep (triInitOf N) N.ntX1 N.ntZ1 a (cy * N.ntZ1 ^ 6) hx1 hzn1
    rfl hz2 hz3 (triInitOf_X0_sum N) (triInitOf_Y0_sum N) (triInitOf_dX_zero N) hdY hraw
    hzne (fun e => triJet_hzS0 hN e)

end Model

end FiniteInertialLaurentModel
end Saari.EqualMass
