import SaariVerification.ReducedRectangleVelocity

namespace SaariVerification

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem inertia_coordinate_scale (x y : ι → ℝ) (s : ℝ) :
    inertia (fun i => s * x i) (fun i => s * y i) = s ^ 2 * inertia x y := by
  simp only [inertia, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype ι] in
theorem newtonDistance_coordinate_scale (x y : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) (i j : ι) :
    newtonDistance (fun k => s * x k) (fun k => s * y k) i j = s * newtonDistance x y i j := by
  unfold newtonDistance
  rw [show squaredDistance (s * x i, s * y i) (s * x j, s * y j) =
    s ^ 2 * squaredDistance (x i, y i) (x j, y j) by simp only [squaredDistance]; ring]
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

theorem newtonPotential_coordinate_scale (x y : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    newtonPotential (fun k => s * x k) (fun k => s * y k) = s⁻¹ * newtonPotential x y := by
  unfold newtonPotential
  simp only [newtonDistance_coordinate_scale x y s hs, mul_inv, ← Finset.mul_sum, mul_div_assoc]

namespace NewtonianTrajectory

/-- A positive inertia and a normalized potential above the square value
are attained by a nonsquare rectangle at the prescribed inertia. -/
theorem exists_rectangle_at_fixed_inertia_potential {I U : ℝ} (hI : 0 < I)
    (hU : rectanglePotential 1 < Real.sqrt I * U) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      inertia (rectangleX a) (rectangleY b) = I ∧ newtonPotential (rectangleX a) (rectangleY b) = U := by
  obtain ⟨a, b, ha, hb, hab, _, _, hUnit, _, hPotential⟩ := exists_unit_rectangle_at_potential hU
  let s := Real.sqrt I
  have hs : 0 < s := Real.sqrt_pos.mpr hI
  have hSq : s ^ 2 = I := Real.sq_sqrt hI.le
  have hX : rectangleX (s * a) = fun i => s * rectangleX a i := by
    funext i
    fin_cases i <;> simp [rectangleX]
  have hY : rectangleY (s * b) = fun i => s * rectangleY b i := by
    funext i
    fin_cases i <;> simp [rectangleY]
  refine ⟨s * a, s * b, mul_pos hs ha, mul_pos hs hb, ?_, ?_, ?_⟩
  · intro he
    exact hab (mul_left_cancel₀ hs.ne' he)
  · rw [hX, hY, inertia_coordinate_scale, hUnit, mul_one, hSq]
  · rw [hX, hY, newtonPotential_coordinate_scale _ _ _ hs.le, hPotential]
    exact inv_mul_cancel_left₀ hs.ne' U

end NewtonianTrajectory
end SaariVerification
