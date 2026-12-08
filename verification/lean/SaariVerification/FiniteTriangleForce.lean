import Mathlib.Tactic

/-!
The Newtonian force on the leading divided triangle cannot vanish in
both circular columns when all three signed lengths are nonzero.
-/
namespace SaariVerification

open scoped BigOperators

/-- The signed lengths are ordered along the cyclic edges `01`, `12`,
    and `20`. -/
def triangleEdgeProduct {R : Type*} [Ring R] (x y : Fin 3 → R) : Fin 3 → R :=
  ![(x 1 - x 0) * (y 1 - y 0), (x 2 - x 1) * (y 2 - y 1), (x 0 - x 2) * (y 0 - y 2)]

/-- On edges `01`, `12`, and `20`, a weight multiplies the difference
    of the two endpoints in the chosen coordinate. -/
def triangleWeightedForce {R : Type*} [Ring R] (w x : Fin 3 → R) : Fin 3 → R :=
  ![(x 1 - x 0) * w 0 + (x 2 - x 0) * w 2,
    (x 0 - x 1) * w 0 + (x 2 - x 1) * w 1,
    (x 1 - x 2) * w 1 + (x 0 - x 2) * w 2]

/-- The force matrix of the divided internal triangle with equal masses. -/
def triangleNewtonForce {K : Type*} [Field K] (β x : Fin 3 → K) : Fin 3 → K :=
  ![(x 1 - x 0) / β 0 ^ 3 + (x 2 - x 0) / β 2 ^ 3,
    (x 0 - x 1) / β 0 ^ 3 + (x 2 - x 1) / β 1 ^ 3,
    (x 1 - x 2) / β 1 ^ 3 + (x 0 - x 2) / β 2 ^ 3]

@[simp] theorem triangleEdgeProduct_zero {R : Type*} [Ring R] (x y : Fin 3 → R) :
    triangleEdgeProduct x y 0 = (x 1 - x 0) * (y 1 - y 0) := rfl

@[simp] theorem triangleEdgeProduct_one {R : Type*} [Ring R] (x y : Fin 3 → R) :
    triangleEdgeProduct x y 1 = (x 2 - x 1) * (y 2 - y 1) := rfl

@[simp] theorem triangleEdgeProduct_two {R : Type*} [Ring R] (x y : Fin 3 → R) :
    triangleEdgeProduct x y 2 = (x 0 - x 2) * (y 0 - y 2) := rfl

/-- Nonzero signed lengths make the vertices distinct in the left circular column. -/
theorem triangle_left_column_injective {K : Type*} [Field K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) : Function.Injective x := by
  have h01 : x 0 ≠ x 1 := by
    intro h
    have he := hSq 0
    rw [triangleEdgeProduct_zero, h, sub_self, zero_mul] at he
    exact pow_ne_zero 2 (hβ 0) he
  have h12 : x 1 ≠ x 2 := by
    intro h
    have he := hSq 1
    rw [triangleEdgeProduct_one, h, sub_self, zero_mul] at he
    exact pow_ne_zero 2 (hβ 1) he
  have h02 : x 0 ≠ x 2 := by
    intro h
    have he := hSq 2
    rw [triangleEdgeProduct_two, h, sub_self, zero_mul] at he
    exact pow_ne_zero 2 (hβ 2) he
  intro i j he
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (h01 he).elim
  | exact (h01 he.symm).elim
  | exact (h02 he).elim
  | exact (h02 he.symm).elim
  | exact (h12 he).elim
  | exact (h12 he.symm).elim

theorem map_triangle_edge_product {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (x y : Fin 3 → R) (i : Fin 3) :
    f (triangleEdgeProduct x y i) = triangleEdgeProduct (f ∘ x) (f ∘ y) i := by
  fin_cases i
  · change f (triangleEdgeProduct x y 0) = triangleEdgeProduct (f ∘ x) (f ∘ y) 0
    simp only [triangleEdgeProduct_zero, Function.comp_apply, map_mul, map_sub]
  · change f (triangleEdgeProduct x y 1) = triangleEdgeProduct (f ∘ x) (f ∘ y) 1
    simp only [triangleEdgeProduct_one, Function.comp_apply, map_mul, map_sub]
  · change f (triangleEdgeProduct x y 2) = triangleEdgeProduct (f ∘ x) (f ∘ y) 2
    simp only [triangleEdgeProduct_two, Function.comp_apply, map_mul, map_sub]

@[simp] theorem triangleNewtonForce_zero {K : Type*} [Field K] (β x : Fin 3 → K) :
    triangleNewtonForce β x 0 = (x 1 - x 0) / β 0 ^ 3 + (x 2 - x 0) / β 2 ^ 3 := rfl

@[simp] theorem triangleNewtonForce_one {K : Type*} [Field K] (β x : Fin 3 → K) :
    triangleNewtonForce β x 1 = (x 0 - x 1) / β 0 ^ 3 + (x 2 - x 1) / β 1 ^ 3 := rfl

@[simp] theorem triangleNewtonForce_two {K : Type*} [Field K] (β x : Fin 3 → K) :
    triangleNewtonForce β x 2 = (x 1 - x 2) / β 1 ^ 3 + (x 0 - x 2) / β 2 ^ 3 := rfl

private theorem fourth_root_and_shift_impossible {K : Type*} [Field K] [CharZero K]
    (t : K) (h : t ^ 4 = 1) (h' : (t - 1) ^ 4 = 1) : False := by
  have h₀ : (15 : K) = 0 := by
    linear_combination (4 * t ^ 3 - 14 * t ^ 2 + 20 * t - 15) * h -
      (4 * t ^ 3 + 2 * t ^ 2 + 4 * t + 5) * h'
  exact (by norm_num : (15 : K) ≠ 0) h₀

private theorem fourth_pow_of_scaled_square_cube {K : Type*} [Field K]
    (r b t : K) (hb : b ≠ 0) (ht : t ≠ 0) (hSq : r ^ 2 = t ^ 2 * b ^ 2)
    (hCube : (r ^ 3) ^ 2 = (t * b ^ 3) ^ 2) : t ^ 4 = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  apply mul_right_cancel₀ (pow_ne_zero 6 hb)
  calc
    t ^ 2 * t ^ 4 * b ^ 6 = (t ^ 2 * b ^ 2) ^ 3 := by ring
    _ = (r ^ 2) ^ 3 := by rw [hSq]
    _ = (r ^ 3) ^ 2 := by ring
    _ = (t * b ^ 3) ^ 2 := hCube
    _ = t ^ 2 * 1 * b ^ 6 := by ring

set_option maxHeartbeats 1900000 in
/-- If all three signed lengths are nonzero and their squares are the
    circular edge products, the force matrix cannot kill both columns. -/
theorem triangle_newton_force_kernel_false {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hX : ∀ i, triangleNewtonForce β x i = 0)
    (hY : ∀ i, triangleNewtonForce β y i = 0) : False := by
  let p := x 1 - x 0
  let q := x 2 - x 0
  let a := y 1 - y 0
  let b := y 2 - y 0
  have h₀ : β 0 ^ 2 = p * a := hSq 0
  have h₁ : β 1 ^ 2 = (q - p) * (b - a) := by
    have he := hSq 1
    change β 1 ^ 2 = (x 2 - x 1) * (y 2 - y 1) at he
    dsimp only [p, q, a, b]
    linear_combination he
  have h₂ : β 2 ^ 2 = q * b := by
    have he := hSq 2
    change β 2 ^ 2 = (x 0 - x 2) * (y 0 - y 2) at he
    dsimp only [q, b]
    linear_combination he
  have hp₀ : p ≠ 0 := fun he => (pow_ne_zero 2 (hβ 0)) (by rw [h₀, he, zero_mul])
  have hq₀ : q ≠ 0 := fun he => (pow_ne_zero 2 (hβ 2)) (by rw [h₂, he, zero_mul])
  have hqp : q - p ≠ 0 := fun he => (pow_ne_zero 2 (hβ 1)) (by rw [h₁, he, zero_mul])
  have hClear₀ (u v : K) (he : u / β 0 ^ 3 + v / β 2 ^ 3 = 0) :
      v * β 0 ^ 3 = -(u * β 2 ^ 3) := by
    field_simp [hβ 0, hβ 2] at he
    linear_combination he
  have hFx : q * β 0 ^ 3 = -(p * β 2 ^ 3) := hClear₀ _ _ (hX 0)
  have hFy : b * β 0 ^ 3 = -(a * β 2 ^ 3) := hClear₀ _ _ (hY 0)
  have hCross : b * p = q * a := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (hβ 0))
    linear_combination p * hFy - a * hFx
  let t := q / p
  have htp : t * p = q := div_mul_cancel₀ q hp₀
  have ht₀ : t ≠ 0 := div_ne_zero hq₀ hp₀
  have htp₁ : (t - 1) * p = q - p := by rw [sub_mul, htp, one_mul]
  have ht₁ : t - 1 ≠ 0 := fun he => hqp (by rw [← htp₁, he, zero_mul])
  have hta : b = t * a := by
    apply mul_right_cancel₀ hp₀
    rw [mul_right_comm t a p, htp]
    exact hCross
  have hLength₂ : β 2 ^ 2 = t ^ 2 * β 0 ^ 2 := by
    rw [h₂, h₀, ← htp, hta]
    ring
  have hLength₁ : β 1 ^ 2 = (t - 1) ^ 2 * β 0 ^ 2 := by
    rw [h₁, h₀, ← htp₁, hta]
    ring
  have hCube₂ : β 2 ^ 3 = -(t * β 0 ^ 3) := by
    apply mul_left_cancel₀ hp₀
    linear_combination hFx + β 0 ^ 3 * htp
  have hFx₁ : p * β 1 ^ 3 = (q - p) * β 0 ^ 3 := by
    have he := hX 1
    change (x 0 - x 1) / β 0 ^ 3 + (x 2 - x 1) / β 1 ^ 3 = 0 at he
    field_simp [hβ 0, hβ 1] at he
    dsimp only [p, q]
    linear_combination -he
  have hCube₁ : β 1 ^ 3 = (t - 1) * β 0 ^ 3 := by
    apply mul_left_cancel₀ hp₀
    linear_combination hFx₁ - β 0 ^ 3 * htp₁
  exact fourth_root_and_shift_impossible t
    (fourth_pow_of_scaled_square_cube _ _ _ (hβ 0) ht₀ hLength₂ (by rw [hCube₂, neg_sq]))
    (fourth_pow_of_scaled_square_cube _ _ _ (hβ 0) ht₁ hLength₁ (by rw [hCube₁]))

end SaariVerification
