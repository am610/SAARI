import SaariVerification.FiniteTriangleForce

/-!
Pairing the two critical force equations reduces the leading divided
triangle to cube-root phases and a scalar force matrix.
-/
namespace SaariVerification

open scoped BigOperators

/-- The bilinear pairing of the force matrix is the negative sum of the
weighted products of the cyclic differences. -/
theorem triangle_force_pairing {K : Type*} [Field K] (β x y : Fin 3 → K) :
    (∑ i, x i * triangleNewtonForce β y i) =
      -(∑ i, triangleEdgeProduct x y i / β i ^ 3) := by
  simp only [Fin.sum_univ_three, triangleNewtonForce_zero, triangleNewtonForce_one,
    triangleNewtonForce_two, triangleEdgeProduct_zero, triangleEdgeProduct_one, triangleEdgeProduct_two,
    div_eq_mul_inv]
  ring

/-- Pairing the Newtonian force with the other circular column gives
    the negative signed reciprocal potential. -/
theorem triangle_newton_force_signed_pairing {K : Type*} [Field K] (β x y : Fin 3 → K)
    (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) :
    (∑ i, x i * triangleNewtonForce β y i) = -(∑ i, (β i)⁻¹) := by
  have h (i : Fin 3) : triangleEdgeProduct x y i / β i ^ 3 = (β i)⁻¹ := by
    rw [← hSq i]
    field_simp [hβ i]
    ring
  simp only [triangle_force_pairing, h]

/-- Exchanging the circular columns preserves their edge products. -/
theorem triangle_edge_product_swap {R : Type*} [CommRing R] (x y : Fin 3 → R) (i : Fin 3) :
    triangleEdgeProduct y x i = triangleEdgeProduct x y i := by
  fin_cases i
  · change triangleEdgeProduct y x 0 = triangleEdgeProduct x y 0
    simp [mul_comm]
  · change triangleEdgeProduct y x 1 = triangleEdgeProduct x y 1
    simp [mul_comm]
  · change triangleEdgeProduct y x 2 = triangleEdgeProduct x y 2
    simp [mul_comm]

private theorem triangle_force_eigenvalue_pairing {K : Type*} [Field K] (β x y : Fin 3 → K)
    (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (l₂ : K) (hY : ∀ i, triangleNewtonForce β y i = l₂ * y i) :
    l₂ * (∑ i, x i * y i) = -(∑ i, (β i)⁻¹) := by
  calc
    _ = ∑ i, x i * triangleNewtonForce β y i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hY]
      ring
    _ = _ := triangle_newton_force_signed_pairing β x y hβ hSq

/-- At a zero-potential triangle with scalar acceleration in each
    circular column, their bilinear pairing is zero. -/
theorem critical_triangle_circular_pairing_eq_zero {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (l₁ l₂ : K) (hX : ∀ i, triangleNewtonForce β x i = l₁ * x i)
    (hY : ∀ i, triangleNewtonForce β y i = l₂ * y i) : (∑ i, x i * y i) = 0 := by
  have hLeft := triangle_force_eigenvalue_pairing β y x hβ
    (fun i => (hSq i).trans (triangle_edge_product_swap x y i).symm) l₁ hX
  simp only [mul_comm (y _) (x _), hU, neg_zero] at hLeft
  have hRight := triangle_force_eigenvalue_pairing β x y hβ hSq l₂ hY
  rw [hU, neg_zero] at hRight
  by_contra hDot
  have hl₁ := (mul_eq_zero.mp hLeft).resolve_right hDot
  have hl₂ := (mul_eq_zero.mp hRight).resolve_right hDot
  exact triangle_newton_force_kernel_false β x y hβ hSq
    (fun i => by rw [hX, hl₁, zero_mul]) (fun i => by rw [hY, hl₂, zero_mul])

/-- In a centered triangle the sum of edge products is three times
    the bilinear pairing of the two columns. -/
theorem triangle_centered_sum_edge_products {K : Type*} [Field K]
    (x y : Fin 3 → K) (hX : (∑ i, x i) = 0) :
    (∑ i, triangleEdgeProduct x y i) = 3 * (∑ i, x i * y i) := by
  simp only [Fin.sum_univ_three, triangleEdgeProduct_zero, triangleEdgeProduct_one,
    triangleEdgeProduct_two] at hX ⊢
  linear_combination -(y 0 + y 1 + y 2) * hX

/-- For the critical nontrue triangle, zero potential and orthogonal
    centered columns force the squared lengths to sum to zero. -/
theorem critical_triangle_squared_lengths_sum_eq_zero {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (hCenterX : (∑ i, x i) = 0)
    (l₁ l₂ : K) (hX : ∀ i, triangleNewtonForce β x i = l₁ * x i)
    (hY : ∀ i, triangleNewtonForce β y i = l₂ * y i) : (∑ i, β i ^ 2) = 0 := by
  simp only [hSq, triangle_centered_sum_edge_products x y hCenterX,
    critical_triangle_circular_pairing_eq_zero β x y hβ hSq hU l₁ l₂ hX hY, mul_zero]

private theorem triangle_signed_lengths_symmetric_sums {K : Type*} [Field K] [CharZero K]
    (β : Fin 3 → K) (hβ : ∀ i, β i ≠ 0) (hU : (∑ i, (β i)⁻¹) = 0)
    (hSq : (∑ i, β i ^ 2) = 0) : β 0 + β 1 + β 2 = 0 ∧ β 0 * β 1 + β 1 * β 2 + β 2 * β 0 = 0 := by
  have hPair : β 0 * β 1 + β 1 * β 2 + β 2 * β 0 = 0 := by
    rw [Fin.sum_univ_three] at hU
    field_simp [hβ 0, hβ 1, hβ 2] at hU
    linear_combination hU
  have hSquared : (β 0 + β 1 + β 2) ^ 2 = 0 := by
    rw [Fin.sum_univ_three] at hSq
    linear_combination hSq + 2 * hPair
  exact ⟨pow_eq_zero hSquared, hPair⟩

/-- Nonzero signed lengths with zero reciprocal sum and zero squared
    sum have equal cubes. -/
theorem triangle_signed_lengths_cubes_eq {K : Type*} [Field K] [CharZero K]
    (β : Fin 3 → K) (hβ : ∀ i, β i ≠ 0) (hU : (∑ i, (β i)⁻¹) = 0)
    (hSq : (∑ i, β i ^ 2) = 0) : ∀ i, β i ^ 3 = β 0 * β 1 * β 2 := by
  obtain ⟨hSum, hPair⟩ := triangle_signed_lengths_symmetric_sums β hβ hU hSq
  intro i
  fin_cases i
  · change β 0 ^ 3 = β 0 * β 1 * β 2
    linear_combination β 0 ^ 2 * hSum - β 0 * hPair
  · change β 1 ^ 3 = β 0 * β 1 * β 2
    linear_combination β 1 ^ 2 * hSum - β 1 * hPair
  · change β 2 ^ 3 = β 0 * β 1 * β 2
    linear_combination β 2 ^ 2 * hSum - β 2 * hPair

set_option maxHeartbeats 2500000 in
/-- The critical centered circular columns are proportional and null
    when both are force eigenvectors and the signed potential vanishes. -/
theorem critical_triangle_proportional_null_columns {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (l₁ l₂ : K) (hX : ∀ i, triangleNewtonForce β x i = l₁ * x i)
    (hY : ∀ i, triangleNewtonForce β y i = l₂ * y i) :
    ∃ κ : K, κ ≠ 0 ∧ (∀ i, y i = κ * x i) ∧ (∑ i, x i ^ 2) = 0 := by
  have hSquared := critical_triangle_squared_lengths_sum_eq_zero β x y hβ hSq hU hCenterX l₁ l₂ hX hY
  obtain ⟨hSum, hPair⟩ := triangle_signed_lengths_symmetric_sums β hβ hU hSquared
  have hDot := critical_triangle_circular_pairing_eq_zero β x y hβ hSq hU l₁ l₂ hX hY
  rw [Fin.sum_univ_three] at hSquared
  have hPairSq : β 0 ^ 2 * β 1 ^ 2 + β 1 ^ 2 * β 2 ^ 2 + β 2 ^ 2 * β 0 ^ 2 = 0 := by
    linear_combination (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) * hPair - 2 * β 0 * β 1 * β 2 * hSum
  have hDisc : (β 0 ^ 2 + β 2 ^ 2 - β 1 ^ 2) ^ 2 - 4 * β 0 ^ 2 * β 2 ^ 2 = 0 := by
    have hR : β 0 ^ 2 + β 2 ^ 2 - β 1 ^ 2 = -2 * β 1 ^ 2 := by linear_combination hSquared
    rw [hR]
    linear_combination (4 * β 1 ^ 2) * hSquared - 4 * hPairSq
  let a := x 1 - x 0
  let b := x 2 - x 0
  let c := y 1 - y 0
  let d := y 2 - y 0
  have h₀ : β 0 ^ 2 = a * c := hSq 0
  have h₁ : β 1 ^ 2 = (b - a) * (d - c) := by
    have he := hSq 1
    change β 1 ^ 2 = (x 2 - x 1) * (y 2 - y 1) at he
    dsimp only [a, b, c, d]
    linear_combination he
  have h₂ : β 2 ^ 2 = b * d := by
    have he := hSq 2
    change β 2 ^ 2 = (x 0 - x 2) * (y 0 - y 2) at he
    dsimp only [b, d]
    linear_combination he
  have ha : a ≠ 0 := fun he => pow_ne_zero 2 (hβ 0) (by rw [h₀, he, zero_mul])
  have hc : c ≠ 0 := fun he => pow_ne_zero 2 (hβ 0) (by rw [h₀, he, mul_zero])
  have hAdd : a * d + b * c = β 0 ^ 2 + β 2 ^ 2 - β 1 ^ 2 := by
    linear_combination -h₀ - h₂ + h₁
  have hCross : a * d = b * c := by
    apply sub_eq_zero.mp
    apply pow_eq_zero (n := 2)
    calc
      (a * d - b * c) ^ 2 = (a * d + b * c) ^ 2 - 4 * (a * c) * (b * d) := by ring
      _ = 0 := by rw [hAdd, ← h₀, ← h₂]; exact hDisc
  let κ := c / a
  have hκ : κ ≠ 0 := div_ne_zero hc ha
  have hκa : κ * a = c := div_mul_cancel₀ c ha
  have hκb : κ * b = d := by
    apply mul_right_cancel₀ ha
    rw [mul_right_comm, hκa, mul_comm c b, ← hCross, mul_comm]
  have hAffine (i : Fin 3) : y i = κ * x i + (y 0 - κ * x 0) := by
    fin_cases i
    · change y 0 = κ * x 0 + (y 0 - κ * x 0)
      ring
    · change y 1 = κ * x 1 + (y 0 - κ * x 0)
      dsimp only [a, c] at hκa
      linear_combination -hκa
    · change y 2 = κ * x 2 + (y 0 - κ * x 0)
      dsimp only [b, d] at hκb
      linear_combination -hκb
  rw [Fin.sum_univ_three] at hCenterX hCenterY
  have hConstant : y 0 - κ * x 0 = 0 := by
    have he : 3 * (y 0 - κ * x 0) = 0 := by
      rw [hAffine 0, hAffine 1, hAffine 2] at hCenterY
      linear_combination hCenterY - κ * hCenterX
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hProportional (i : Fin 3) : y i = κ * x i := by rw [hAffine i, hConstant, add_zero]
  refine ⟨κ, hκ, hProportional, ?_⟩
  apply mul_left_cancel₀ hκ
  rw [mul_zero, Finset.mul_sum, ← hDot]
  apply Finset.sum_congr rfl
  intro i _
  rw [hProportional i]
  ring

/-- A centered null triangle column with three nonzero edge products
    has three distinct nonzero entries, giving three exterior targets. -/
theorem centered_null_triangle_column_distinct_nonzero {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenter : (∑ i, x i) = 0) (hNull : (∑ i, x i ^ 2) = 0) :
    Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  have hDistinct := triangle_left_column_injective β x y hβ hSq
  have h01 : x 0 ≠ x 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (hDistinct he)
  have h02 : x 0 ≠ x 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (hDistinct he)
  have h12 : x 1 ≠ x 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (hDistinct he)
  have hPair (a b : K) (hSum : a + b = 0) (hSquared : a ^ 2 + b ^ 2 = 0) : a = b := by
    have he : 2 * a ^ 2 = 0 := by linear_combination hSquared + (a - b) * hSum
    have ha : a = 0 := pow_eq_zero ((mul_eq_zero.mp he).resolve_left (by norm_num))
    rw [ha, zero_add] at hSum
    exact ha.trans hSum.symm
  refine ⟨hDistinct, ?_⟩
  · rw [Fin.sum_univ_three] at hCenter hNull
    intro i
    fin_cases i
    · change x 0 ≠ 0
      intro he
      simp only [he, zero_add, zero_pow (by decide : 2 ≠ 0)] at hCenter hNull
      exact h12 (hPair _ _ hCenter hNull)
    · change x 1 ≠ 0
      intro he
      simp only [he, add_zero, zero_pow (by decide : 2 ≠ 0)] at hCenter hNull
      exact h02 (hPair _ _ hCenter hNull)
    · change x 2 ≠ 0
      intro he
      simp only [he, add_zero, zero_pow (by decide : 2 ≠ 0)] at hCenter hNull
      exact h01 (hPair _ _ hCenter hNull)

/-- The force matrix for equal signed cubes is scalar on centered
    columns. -/
theorem triangle_force_of_equal_signed_cubes {K : Type*} [Field K] (β x : Fin 3 → K)
    (hCube : ∀ i, β i ^ 3 = β 0 ^ 3) (hX : (∑ i, x i) = 0) :
    ∀ i, triangleNewtonForce β x i = -(3 / β 0 ^ 3) * x i := by
  rw [Fin.sum_univ_three] at hX
  intro i
  fin_cases i
  · change triangleNewtonForce β x 0 = -(3 / β 0 ^ 3) * x 0
    simp only [triangleNewtonForce_zero, hCube, div_eq_mul_inv]
    linear_combination (β 0 ^ 3)⁻¹ * hX
  · change triangleNewtonForce β x 1 = -(3 / β 0 ^ 3) * x 1
    simp only [triangleNewtonForce_one, hCube, div_eq_mul_inv]
    linear_combination (β 0 ^ 3)⁻¹ * hX
  · change triangleNewtonForce β x 2 = -(3 / β 0 ^ 3) * x 2
    simp only [triangleNewtonForce_two, hCube, div_eq_mul_inv]
    linear_combination (β 0 ^ 3)⁻¹ * hX

end SaariVerification
