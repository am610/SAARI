import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
The normalized rectangle family used in the dimension-three argument.
The intermediate value theorem gives a nonsquare rectangle at each
potential strictly above that of the unit-inertia square.
-/
namespace SaariVerification

/-- Potential at unit inertia for a rectangle with half-side ratio t. -/
noncomputable def rectanglePotential (t : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + t ^ 2) * (1 + t⁻¹) + 1)

/-- The two half sides realize the formula with two edges of each side
    length and two unit diagonals. -/
theorem rectangle_half_sides {t : ℝ} (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b = t * a ∧ 4 * (a ^ 2 + b ^ 2) = 1 ∧
      2 / (2 * a) + 2 / (2 * b) + 2 = rectanglePotential t := by
  let s := Real.sqrt (1 + t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  let a : ℝ := (2 * s)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, t * a, ha, mul_pos ht ha, rfl, ?_, ?_⟩
  · dsimp [a]
    field_simp [hs.ne']
    nlinarith only [hss]
  · unfold rectanglePotential
    change 2 / (2 * a) + 2 / (2 * (t * a)) + 2 = 2 * (s * (1 + t⁻¹) + 1)
    dsimp [a]
    field_simp [hs.ne', ht.ne']
    ring

theorem nonsquare_rectangle_at_potential {U : ℝ} (hU : rectanglePotential 1 < U) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ rectanglePotential t = U := by
  have hsq : 2 < rectanglePotential 1 := by
    unfold rectanglePotential
    norm_num
  have hU₀ : 0 < U := by linarith only [hsq, hU]
  let t₀ : ℝ := (U + 1)⁻¹
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₁ : t₀ ≤ 1 := by
    dsimp [t₀]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hsqrt : 1 ≤ Real.sqrt (1 + t₀ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t₀))
  have hlow : U ≤ rectanglePotential t₀ := by
    unfold rectanglePotential
    have hinv : t₀⁻¹ = U + 1 := inv_inv _
    rw [hinv]
    nlinarith only [hU₀,
      mul_nonneg (sub_nonneg.mpr hsqrt) (show 0 ≤ 1 + (U + 1) by positivity)]
  have hcontinuous : ContinuousOn rectanglePotential (Set.Icc t₀ 1) := by
    unfold rectanglePotential
    refine continuousOn_const.mul ((?_: ContinuousOn (fun t : ℝ =>
      Real.sqrt (1 + t ^ 2) * (1 + t⁻¹)) (Set.Icc t₀ 1)).add continuousOn_const)
    refine (Real.continuous_sqrt.continuousOn.comp (continuous_const.add
      (continuous_id.pow 2)).continuousOn (Set.mapsTo_univ _ _)).mul
      (continuousOn_const.add (continuousOn_id.inv₀ ?_))
    intro t ht
    exact (lt_of_lt_of_le ht₀ ht.1).ne'
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' ht₁ hcontinuous ⟨hU.le, hlow⟩
  refine ⟨t, lt_of_lt_of_le ht₀ ht.1, lt_of_le_of_ne ht.2 ?_, heq⟩
  intro h
  rw [h] at heq
  exact hU.ne heq

/-- The rational parametrization used by the rectangle calculation
represents every positive pair of half sides up to a positive scale. -/
theorem rectangle_rational_half_sides {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ u s : ℝ, 0 < u ∧ u < 1 ∧ 0 < s ∧
      a = s * (1 - u ^ 2) ∧ b = s * (2 * u) ∧
      Real.sqrt (a ^ 2 + b ^ 2) = s * (1 + u ^ 2) ∧
      (a ≠ b → u ^ 2 + 2 * u - 1 ≠ 0) := by
  let d := Real.sqrt (a ^ 2 + b ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hSq : d ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hdb : b < d := by
    by_contra! h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b + d by positivity), hSq,
      sq_pos_of_pos ha]
  let u := b / (a + d)
  let s := (a + d) / 2
  have had : 0 < a + d := add_pos ha hd
  have hu : 0 < u := div_pos hb had
  have hu₁ : u < 1 := (div_lt_iff₀ had).mpr (by linarith)
  have hs : 0 < s := div_pos had (by norm_num)
  have hB : b = s * (2 * u) := by
    dsimp only [s, u]
    field_simp [had.ne']; ring
  have hA : a = s * (1 - u ^ 2) := by
    dsimp only [s, u]
    field_simp [had.ne']
    linear_combination -(a + d) * hSq
  have hD : d = s * (1 + u ^ 2) := by
    have he : a + d = 2 * s := by dsimp [s]; ring
    linear_combination he - hA
  refine ⟨u, s, hu, hu₁, hs, hA, hB, hD, fun hab hSquare => hab ?_⟩
  linear_combination hA - hB - s * hSquare

end SaariVerification
