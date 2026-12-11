import SaariVerification.ReducedRectangleVelocity

namespace SaariVerification.NewtonianTrajectory

/-- A positive rectangle whose corner force is radial has equal half sides.
The diagonal force has the same multiplier in both Cartesian components. -/
theorem rectangle_eq_of_radial_corner_force {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : newtonAcceleration (rectangleX a) (rectangleY b) (rectangleX a) 0 = μ * a)
    (hy : newtonAcceleration (rectangleX a) (rectangleY b) (rectangleY b) 0 = μ * b) : a = b := by
  let d := 2 * Real.sqrt (a ^ 2 + b ^ 2)
  have hX : newtonAcceleration (rectangleX a) (rectangleY b) (rectangleX a) 0 =
      (-2 * ((2 * a) ^ 3)⁻¹ - 2 * (d ^ 3)⁻¹) * a := by
    simp only [newtonAcceleration, Fin.sum_univ_four]
    rw [rectangle_cartesian_distances ha hb (0, 0), rectangle_cartesian_distances ha hb (0, 1),
      rectangle_cartesian_distances ha hb (0, 2), rectangle_cartesian_distances ha hb (0, 3)]
    simp [rectangleX, rectangleReciprocal, d, div_eq_mul_inv]
    ring
  have hY : newtonAcceleration (rectangleX a) (rectangleY b) (rectangleY b) 0 =
      (-2 * ((2 * b) ^ 3)⁻¹ - 2 * (d ^ 3)⁻¹) * b := by
    simp only [newtonAcceleration, Fin.sum_univ_four]
    rw [rectangle_cartesian_distances ha hb (0, 0), rectangle_cartesian_distances ha hb (0, 1),
      rectangle_cartesian_distances ha hb (0, 2), rectangle_cartesian_distances ha hb (0, 3)]
    simp [rectangleY, rectangleReciprocal, d, div_eq_mul_inv]
    ring
  rw [hX] at hx
  rw [hY] at hy
  have hMultiplierX := mul_right_cancel₀ ha.ne' hx
  have hMultiplierY := mul_right_cancel₀ hb.ne' hy
  have hInv : (((2 * a) ^ 3)⁻¹ : ℝ) = ((2 * b) ^ 3)⁻¹ := by linarith only [hMultiplierX, hMultiplierY]
  have hCube := inv_injective hInv
  have hPos : 0 < (2 * a) ^ 2 + 4 * a * b + (2 * b) ^ 2 := by positivity
  have hProduct : (2 * a - 2 * b) * ((2 * a) ^ 2 + 4 * a * b + (2 * b) ^ 2) = 0 := by
    calc
      _ = (2 * a) ^ 3 - (2 * b) ^ 3 := by ring
      _ = 0 := sub_eq_zero.mpr hCube
  linarith only [(mul_eq_zero.mp hProduct).resolve_right hPos.ne']

end SaariVerification.NewtonianTrajectory
