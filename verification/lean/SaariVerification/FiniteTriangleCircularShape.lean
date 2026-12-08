import SaariVerification.FiniteTriangleForce

/-!
Normalized circular coordinates of a centered triangle, and the
restrictions imposed by zero signed potential.
-/
namespace SaariVerification

open scoped BigOperators

/-- The centered circular column whose two differences from the first
    body are `1` and `t`. -/
def triangleCenteredColumn {F : Type*} [Field F] (t : F) : Fin 3 → F :=
  ![-(1 + t) / 3, (2 - t) / 3, (2 * t - 1) / 3]

/-- A centered column is its normalized column multiplied by the first
    relative coordinate. -/
theorem triangle_centered_column_factorization {F : Type*} [Field F] [CharZero F]
    (x : Fin 3 → F) (hCenter : (∑ i, x i) = 0) (hh : x 1 - x 0 ≠ 0) :
    let h := x 1 - x 0
    let X := (x 2 - x 0) / h
    ∀ i, x i = h * triangleCenteredColumn X i := by
  intro h X i
  have hX : h * X = x 2 - x 0 := mul_div_cancel₀ _ hh
  have hThree : (3 : F) ≠ 0 := by norm_num
  rw [Fin.sum_univ_three] at hCenter
  fin_cases i
  · change x 0 = h * (-(1 + X) / 3)
    rw [← mul_div_assoc]
    apply (eq_div_iff hThree).2
    dsimp only [h] at hX ⊢
    linear_combination hCenter + hX
  · change x 1 = h * ((2 - X) / 3)
    rw [← mul_div_assoc]
    apply (eq_div_iff hThree).2
    dsimp only [h] at hX ⊢
    linear_combination hCenter + hX
  · change x 2 = h * ((2 * X - 1) / 3)
    rw [← mul_div_assoc]
    apply (eq_div_iff hThree).2
    dsimp only [h] at hX ⊢
    linear_combination hCenter - 2 * hX

/-- The two normalized circular ratios have product equal to the square
    of the `02` length ratio. Shifting both ratios by one gives the square
    of the `12` length ratio. -/
theorem triangle_circular_shape_equations {F : Type*} [Field F]
    (β x y : Fin 3 → F) (hβ : β 0 ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    let X := (x 2 - x 0) / a
    let Y := (y 2 - y 0) / b
    a ≠ 0 ∧ b ≠ 0 ∧ a * b = β 0 ^ 2 ∧ X * Y = (β 2 / β 0) ^ 2 ∧
      X + Y = 1 + (β 2 / β 0) ^ 2 - (β 1 / β 0) ^ 2 := by
  intro a b X Y
  have h₀ : β 0 ^ 2 = a * b := hSq 0
  have ha : a ≠ 0 := fun he => pow_ne_zero 2 hβ (by rw [h₀, he, zero_mul])
  have hb : b ≠ 0 := fun he => pow_ne_zero 2 hβ (by rw [h₀, he, mul_zero])
  have hProduct : X * Y = (β 2 / β 0) ^ 2 := by
    change ((x 2 - x 0) / a) * ((y 2 - y 0) / b) = _
    rw [div_mul_div_comm, ← h₀, div_pow]
    congr 1
    have he := hSq 2
    change β 2 ^ 2 = (x 0 - x 2) * (y 0 - y 2) at he
    linear_combination -he
  have hShift (z₀ z₁ z₂ : F) (hz : z₁ - z₀ ≠ 0) :
      (z₂ - z₀) / (z₁ - z₀) - 1 = (z₂ - z₁) / (z₁ - z₀) := by
    rw [← div_self hz, ← sub_div]
    congr 1
    ring
  have hShiftProduct : (X - 1) * (Y - 1) = (β 1 / β 0) ^ 2 := by
    change (((x 2 - x 0) / (x 1 - x 0)) - 1) * (((y 2 - y 0) / (y 1 - y 0)) - 1) = _
    rw [hShift _ _ _ ha, hShift _ _ _ hb, div_mul_div_comm, div_pow]
    exact congrArg₂ (· / ·) (hSq 1).symm h₀.symm
  refine ⟨ha, hb, h₀.symm, hProduct, ?_⟩
  linear_combination hProduct - hShiftProduct

/-- Zero signed potential expresses the third signed length ratio as
    `-λ / (1 + λ)`, with a nonzero denominator. -/
theorem triangle_zero_potential_ratio {F : Type*} [Field F]
    (β : Fin 3 → F) (hβ : ∀ i, β i ≠ 0) (hU : (∑ i, (β i)⁻¹) = 0) :
    let ell := β 2 / β 0
    1 + ell ≠ 0 ∧ β 1 / β 0 = -ell / (1 + ell) := by
  intro ell
  have hRel : β 1 * (β 0 + β 2) = -(β 0 * β 2) := by
    rw [Fin.sum_univ_three] at hU
    field_simp [hβ 0, hβ 1, hβ 2] at hU
    linear_combination hU
  have hSum : 1 + ell = (β 0 + β 2) / β 0 := by
    rw [add_div, div_self (hβ 0)]
  have hSum₀ : β 0 + β 2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hRel
    exact (neg_ne_zero.mpr (mul_ne_zero (hβ 0) (hβ 2))) hRel.symm
  have hn : 1 + ell ≠ 0 := by rw [hSum]; exact div_ne_zero hSum₀ (hβ 0)
  refine ⟨hn, (eq_div_iff hn).2 ?_⟩
  rw [hSum, div_mul_div_comm, hRel]
  dsimp only [ell]
  field_simp [hβ 0]
  ring

end SaariVerification
