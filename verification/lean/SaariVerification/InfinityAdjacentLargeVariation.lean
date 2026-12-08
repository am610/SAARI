import SaariVerification.InfinityAdjacentAffineInertia

namespace SaariVerification

set_option maxHeartbeats 4700000 in
/-- Variation of the projective pole ratios forces at least one
of the two large relative coordinates to vary in an affine residue. -/
theorem infinity_adjacent_large_coordinate_varies {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (h l x y : F) (hh : h ≠ 0) (hl : l ≠ 0)
    (hDx : D (D x) = 0) (hDy : D (D y) = 0)
    (hI : (3 * x - h) * (3 * y - l) = 4 * h * l)
    (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) i)
    (hVar : ∃ i, D (r i / r 0) ≠ 0) : D h ≠ 0 ∨ D l ≠ 0 := by
  classical
  by_contra! hFixed
  obtain ⟨hH, hL⟩ := hFixed
  have hHH : D (D h) = 0 := by rw [hH, map_zero]
  have hConst : D (x / h) = 0 ∧ D y = 0 := by
    rcases infinity_adjacent_affine_inertia_cases D h l x y hh hl hL hHH hDx hDy hI with h | ⟨ha, _, hb⟩
    · exact h
    · have hThree : D (3 : F) = 0 := D.map_natCast 3
      have hFour : D (4 : F) = 0 := D.map_natCast 4
      have e₁ : D (3 * x) = 0 := by rwa [map_sub D, hH, sub_zero] at ha
      have e₂ : D (3 * y) = 0 := by
        have he := congrArg D hb
        rw [map_sub D, hL, sub_zero, D.leibniz_div_const _ _ ha] at he
        simpa only [D.leibniz, hFour, hL, hH, smul_zero, add_zero] using he
      simp only [D.leibniz, hThree, smul_eq_mul, mul_zero, add_zero] at e₁ e₂
      have hx := (mul_eq_zero.mp e₁).resolve_left (by norm_num)
      have hy := (mul_eq_zero.mp e₂).resolve_left (by norm_num)
      exact ⟨by rw [D.leibniz_div_const _ _ hH, hx, smul_zero], hy⟩
  obtain ⟨i, hi⟩ := hVar
  exact hi (infinity_adjacent_affine_pole_ratios_constant D h l x y hh hL hConst.1 hConst.2 r hr hSq i)

end SaariVerification
