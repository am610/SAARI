import SaariVerification.FiniteTriangleMonicBoundary

namespace SaariVerification

/-- Express the exterior conic data using monic slope factors. These
are the same factors that occur in the common scale divisor. -/
theorem finiteTriangleConic_factored_parameters {K : Type*} [Field K] [CharZero K]
    (dX x c q : K) (hdX : dX ≠ 0) (hc : c ≠ 0) (hDen : 1 - c * q ^ 2 ≠ 0) :
    let t := c⁻¹
    let D := q ^ 2 - t
    let U := q ^ 2 - 2 * q + t
    let V := q ^ 2 - 2 * t * q + t
    let S := q * (q - 1) * (q - t)
    let W := q ^ 4 - 4 * (x / dX) * q ^ 3 + (-2 * t + 4 * (x / dX) * (1 + t)) * q ^ 2 -
      4 * (x / dX) * t * q + t ^ 2
    let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
    let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
    let b := (u ^ 2 - 1) / dX
    b ≠ 0 →
      u = U / D ∧ v = -V / D ∧ b = -4 * S / (dX * D ^ 2) ∧ x + b⁻¹ = -dX * W / (4 * S) := by
  intro t D U V S W u v b hb
  have hD : 1 - c * q ^ 2 = -c * D := by
    dsimp only [D, t]
    field_simp [hc]
    ring
  have hU : 2 * c * q - c * q ^ 2 - 1 = -c * U := by
    dsimp only [U, t]
    field_simp [hc]
    ring
  have hV : 1 + c * q ^ 2 - 2 * q = c * V := by
    dsimp only [V, t]
    field_simp [hc]
    ring
  have hD₀ : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hDen)
  have hu : u = U / D := by
    dsimp only [u]
    rw [hU, hD, mul_div_mul_left _ _ (neg_ne_zero.mpr hc)]
  have hv : v = -V / D := by
    dsimp only [v]
    rw [hV, hD, neg_mul, div_neg_eq_neg_div, mul_div_mul_left _ _ hc, neg_div]
  have hDifference : U ^ 2 - D ^ 2 = -4 * S := by
    dsimp only [U, D, S]
    ring
  have hB : b = -4 * S / (dX * D ^ 2) := by
    dsimp only [b]
    rw [hu, div_pow, div_sub_one (pow_ne_zero _ hD₀), hDifference, div_div, mul_comm _ dX]
  have hS : S ≠ 0 := by
    intro he
    rw [hB, he, mul_zero, zero_div] at hb
    exact hb rfl
  have hW : W = D ^ 2 - 4 * (x / dX) * S := by
    dsimp only [W, D, S]
    ring
  refine ⟨hu, hv, hB, ?_⟩
  rw [hB, inv_div, neg_mul, div_neg_eq_neg_div, hW]
  field_simp [hdX, hS]
  ring

end SaariVerification
