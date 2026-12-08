import SaariVerification.AdjacentTangentialDynamics

namespace SaariVerification

open scoped BigOperators

/-- In a leading four-pole shape, the two adjacent zero edges have
opposite circular orientations. -/
theorem infinity_adjacent_circular_orientation {K : Type*} [Field K]
    (x y : Fin 4 → K)
    (h01 : (x 1 - x 0) * (y 1 - y 0) = 0)
    (h02 : (x 2 - x 0) * (y 2 - y 0) = 0)
    (h12 : (x 1 - x 2) * (y 1 - y 2) ≠ 0) :
    ((x 1 - x 0 ≠ 0 ∧ y 1 = y 0) ∧ (y 2 - y 0 ≠ 0 ∧ x 2 = x 0)) ∨
      ((y 1 - y 0 ≠ 0 ∧ x 1 = x 0) ∧ (x 2 - x 0 ≠ 0 ∧ y 2 = y 0)) := by
  have hd : ((x 1 - x 0) - (x 2 - x 0)) * ((y 1 - y 0) - (y 2 - y 0)) ≠ 0 := by
    convert h12 using 1 <;> ring
  rcases opposite_circular_orientation_of_adjacent_zeros
    (x 1 - x 0) (y 1 - y 0) (x 2 - x 0) (y 2 - y 0) h01 h02 hd with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨⟨hu, sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left hu)⟩,
      hv, sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_right hv)⟩
  · exact Or.inr ⟨⟨hu, sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hu)⟩,
      hv, sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left hv)⟩

/-- The leading inertia equation in relative coordinates at the adjacent
zeros. The fourth body's leading position in the centered frame is nonzero. -/
theorem infinity_adjacent_relative_inertia {K : Type*} [Field K] [CharZero K]
    (x y : Fin 4 → K) (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0)
    (hI : ∑ i, x i * y i = 0) (h01 : y 1 = y 0) (h02 : x 2 = x 0)
    (hh : x 1 - x 0 ≠ 0) (hk : y 2 - y 0 ≠ 0) :
    let h := x 1 - x 0
    let k := y 2 - y 0
    let a := x 3 - x 0
    let b := y 3 - y 0
    (3 * a - h) * (3 * b - k) = 4 * h * k ∧ x 3 ≠ 0 ∧ y 3 ≠ 0 := by
  dsimp only
  rw [Fin.sum_univ_four, h02] at hX
  rw [Fin.sum_univ_four, h01] at hY
  rw [Fin.sum_univ_four, h01, h02] at hI
  have hAx : 3 * (x 3 - x 0) - (x 1 - x 0) = 4 * x 3 := by
    linear_combination -hX
  have hBy : 3 * (y 3 - y 0) - (y 2 - y 0) = 4 * y 3 := by
    linear_combination -hY
  rw [hAx, hBy]
  have hX₁ : x 1 = -2 * x 0 - x 3 := by linear_combination hX
  have hY₂ : y 2 = -2 * y 0 - y 3 := by linear_combination hY
  have hE : (4 * x 3) * (4 * y 3) = 4 * (x 1 - x 0) * (y 2 - y 0) := by
    rw [hX₁, hY₂] at hI ⊢
    linear_combination 12 * hI
  refine ⟨hE, ?_⟩
  have hNZ : (4 * x 3) * (4 * y 3) ≠ 0 := by
    rw [hE]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hh) hk
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hNZ), right_ne_zero_of_mul (right_ne_zero_of_mul hNZ)⟩

end SaariVerification
