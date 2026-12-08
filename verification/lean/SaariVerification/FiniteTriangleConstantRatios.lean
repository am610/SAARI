import SaariVerification.FiniteTriangleCircularShape
import Mathlib.RingTheory.Derivation.Basic

/-!
Constant signed-length ratios force the centered circular shape to be
constant after dividing each column by its first edge difference.
-/
namespace SaariVerification

open scoped BigOperators

private theorem centered_column_divided_derivative_zero {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (x : Fin 3 → F) (ha : x 1 - x 0 ≠ 0) (hCenter : (∑ i, x i) = 0)
    (hShape : D ((x 2 - x 0) / (x 1 - x 0)) = 0) :
    ∀ i, D (x i / (x 1 - x 0)) = 0 := by
  let a := x 1 - x 0
  let p (i : Fin 3) := x i / a
  have hS : p 0 + p 1 + p 2 = 0 := by
    rw [Fin.sum_univ_three] at hCenter
    dsimp only [p]
    rw [← add_div, ← add_div, hCenter, zero_div]
  have h₁ : p 1 - p 0 = 1 := by
    dsimp only [p]
    rw [← sub_div]
    exact div_self ha
  have h₂ : p 2 - p 0 = (x 2 - x 0) / a := by
    dsimp only [p]
    rw [← sub_div]
  have hSD := congrArg D hS
  have h₁D := congrArg D h₁
  have h₂D := congrArg D h₂
  simp only [map_add, map_zero] at hSD
  simp only [map_sub, Derivation.map_one_eq_zero] at h₁D
  change D (p 2 - p 0) = D ((x 2 - x 0) / (x 1 - x 0)) at h₂D
  rw [map_sub, hShape] at h₂D
  have h₀D : D (p 0) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (3 : F) ≠ 0)
    linear_combination hSD - h₁D - h₂D
  intro i
  change D (p i) = 0
  fin_cases i
  · exact h₀D
  · change D (p 1) = 0
    rwa [h₀D, sub_zero] at h₁D
  · change D (p 2) = 0
    rwa [h₀D, sub_zero] at h₂D

set_option maxHeartbeats 2500000 in
/-- Constant signed length ratios make the centered circular columns
    differential constants after division by their first edge. -/
theorem triangle_divided_columns_of_constant_length_ratios {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (β x y : Fin 3 → F) (hβ : β 0 ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hRatio₁ : D (β 1 / β 0) = 0) (hRatio₂ : D (β 2 / β 0) = 0) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    a ≠ 0 ∧ b ≠ 0 ∧ (∀ i, D (x i / a) = 0) ∧ (∀ i, D (y i / b) = 0) := by
  let a := x 1 - x 0
  let b := y 1 - y 0
  let X := (x 2 - x 0) / a
  let Y := (y 2 - y 0) / b
  obtain ⟨ha, hb, -, hProduct, hSum⟩ := triangle_circular_shape_equations β x y hβ hSq
  change X * Y = (β 2 / β 0) ^ 2 at hProduct
  change X + Y = 1 + (β 2 / β 0) ^ 2 - (β 1 / β 0) ^ 2 at hSum
  have hSumD := congrArg D hSum
  have hProdD := congrArg D hProduct
  simp only [map_add, map_sub, Derivation.map_one_eq_zero, D.leibniz_pow, hRatio₁, hRatio₂,
    smul_zero, zero_add, sub_zero] at hSumD
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, hRatio₂, smul_zero, mul_zero] at hProdD
  have hDX : D X = 0 := by
    by_cases hXY : X = Y
    · rw [← hXY] at hSumD
      apply mul_left_cancel₀ (by norm_num : (2 : F) ≠ 0)
      linear_combination hSumD
    · have he : (Y - X) * D X = 0 := by linear_combination hProdD - X * hSumD
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hXY))
  have hDY : D Y = 0 := by rwa [hDX, zero_add] at hSumD
  have hX := centered_column_divided_derivative_zero D x ha hCenterX hDX
  have hY := centered_column_divided_derivative_zero D y hb hCenterY hDY
  exact ⟨ha, hb, hX, hY⟩

/-- Constant ratios of the nonzero signed lengths make both centered
    columns force eigenvectors under the divided Newtonian equations. -/
theorem critical_triangle_force_eigenvectors_of_constant_length_ratios {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (β x y : Fin 3 → F) (hβ : β 0 ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hRatio₁ : D (β 1 / β 0) = 0) (hRatio₂ : D (β 2 / β 0) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i) :
    ∃ l₁ l₂ : F, (∀ i, triangleNewtonForce β x i = l₁ * x i) ∧
      ∀ i, triangleNewtonForce β y i = l₂ * y i := by
  let a := x 1 - x 0
  let b := y 1 - y 0
  obtain ⟨ha, hb, hX, hY⟩ := triangle_divided_columns_of_constant_length_ratios
    D β x y hβ hSq hCenterX hCenterY hRatio₁ hRatio₂
  have hScalar (v : Fin 3 → F) (c : F) (hc : c ≠ 0) (hV : ∀ i, D (v i / c) = 0) (i : Fin 3) :
      D (D (v i)) = (D (D c) / c) * v i := by
    calc
      _ = D (D (c * (v i / c))) := by rw [mul_div_cancel₀ _ hc]
      _ = D (D c) * (v i / c) := by
        simp only [D.leibniz, smul_eq_mul, hV, mul_zero, zero_add, add_zero]
        exact mul_comm _ _
      _ = _ := by ring
  exact ⟨D (D a) / a, D (D b) / b,
    fun i => (hForceX i).symm.trans (hScalar x a ha hX i),
    fun i => (hForceY i).symm.trans (hScalar y b hb hY i)⟩

end SaariVerification
