import Mathlib.Tactic

namespace SaariVerification

set_option maxHeartbeats 2100000 in
/-- Proportional circular edge columns give the two proportional
reciprocal profiles through the degenerate triangle identity. -/
theorem transverse_triangle_proportional_reciprocal_profile {K : Type*} [Field K]
    (z₀ z₁ z₂ x₀ x₁ x₂ μ : K) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hz : z₀ + z₁ + z₂ = 0) (hx : x₀ + x₁ + x₂ = 0)
    (h₀ : z₀⁻¹ ^ 2 = μ * x₀ ^ 2) (h₁ : z₁⁻¹ ^ 2 = μ * x₁ ^ 2) (h₂ : z₂⁻¹ ^ 2 = μ * x₂ ^ 2) :
    let q := z₀ * z₁ + z₁ * z₂ + z₂ * z₀
    let s := z₀ * z₁ * z₂
    q = 0 ∨ q ^ 3 + 8 * s ^ 2 = 0 := by
  intro q s
  have hx₂ : x₂ = -x₀ - x₁ := by linear_combination hx
  have hQuad : 2 * ((z₀⁻¹ ^ 2) ^ 2 + (z₁⁻¹ ^ 2) ^ 2 + (z₂⁻¹ ^ 2) ^ 2) -
      (z₀⁻¹ ^ 2 + z₁⁻¹ ^ 2 + z₂⁻¹ ^ 2) ^ 2 = 0 := by
    rw [h₀, h₁, h₂, hx₂]
    ring
  have hS₀ : s ^ 2 * z₀⁻¹ ^ 2 = (z₁ * z₂) ^ 2 := by dsimp only [s]; field_simp [hz₀] <;> ring
  have hS₁ : s ^ 2 * z₁⁻¹ ^ 2 = (z₀ * z₂) ^ 2 := by dsimp only [s]; field_simp [hz₁] <;> ring
  have hS₂ : s ^ 2 * z₂⁻¹ ^ 2 = (z₀ * z₁) ^ 2 := by dsimp only [s]; field_simp [hz₂] <;> ring
  have hz₂' : z₂ = -z₀ - z₁ := by linear_combination hz
  have hPoly : q * (q ^ 3 + 8 * s ^ 2) =
      2 * ((z₁ * z₂) ^ 4 + (z₀ * z₂) ^ 4 + (z₀ * z₁) ^ 4) -
        ((z₁ * z₂) ^ 2 + (z₀ * z₂) ^ 2 + (z₀ * z₁) ^ 2) ^ 2 := by
    dsimp only [q, s]
    rw [hz₂']
    ring
  apply mul_eq_zero.mp
  calc
    _ = s ^ 4 * (2 * ((z₀⁻¹ ^ 2) ^ 2 + (z₁⁻¹ ^ 2) ^ 2 + (z₂⁻¹ ^ 2) ^ 2) -
        (z₀⁻¹ ^ 2 + z₁⁻¹ ^ 2 + z₂⁻¹ ^ 2) ^ 2) := by
      rw [hPoly, pow_mul (z₁ * z₂) 2 2, pow_mul (z₀ * z₂) 2 2, pow_mul (z₀ * z₁) 2 2,
        ← hS₀, ← hS₁, ← hS₂]
      ring
    _ = 0 := by rw [hQuad, mul_zero]

set_option maxHeartbeats 3500000 in
/-- Equality of the three resonant edge forces restricts the reciprocal
profile when the circular columns are independent. -/
theorem transverse_triangle_independent_reciprocal_profile {K : Type*} [Field K] [CharZero K]
    (z₀ z₁ z₂ x₀ x₁ x₂ v : K) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hz : z₀ + z₁ + z₂ = 0) (hx : x₀ + x₁ + x₂ = 0)
    (h₀ : x₀ * (z₀ ^ 5 * (z₁ ^ 3 - z₂ ^ 3)) = v)
    (h₁ : x₁ * (z₁ ^ 5 * (z₂ ^ 3 - z₀ ^ 3)) = v)
    (h₂ : x₂ * (z₂ ^ 5 * (z₀ ^ 3 - z₁ ^ 3)) = v) :
    let q := z₀ * z₁ + z₁ * z₂ + z₂ * z₀
    let s := z₀ * z₁ * z₂
    q = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
  intro q s
  by_cases hv : v = 0
  · left
    have hC₁ := (mul_eq_zero.mp ((mul_eq_zero.mp (h₂.trans hv)).resolve_left hx₂)).resolve_left
      (pow_ne_zero _ hz₂)
    have hC₂ := (mul_eq_zero.mp ((mul_eq_zero.mp (h₁.trans hv)).resolve_left hx₁)).resolve_left
      (pow_ne_zero _ hz₁)
    have hC₁' : z₁ ^ 3 = z₀ ^ 3 := (sub_eq_zero.mp hC₁).symm
    have hC₂' : z₂ ^ 3 = z₀ ^ 3 := sub_eq_zero.mp hC₂
    have hCube : z₀ ^ 3 + z₁ ^ 3 + z₂ ^ 3 = 3 * s := by
      dsimp only [s]
      linear_combination (z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 - z₀ * z₁ - z₁ * z₂ - z₂ * z₀) * hz
    rw [hC₁', hC₂'] at hCube
    have hS : z₀ ^ 3 = s := by
      have he : 3 * (z₀ ^ 3 - s) = 0 := by linear_combination hCube
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))
    have he : z₀ ^ 3 + q * z₀ - s = 0 := by dsimp only [q, s]; linear_combination z₀ ^ 2 * hz
    rw [hS] at he
    exact (mul_eq_zero.mp (show q * z₀ = 0 from by linear_combination he)).resolve_right hz₀
  let a := z₀ ^ 5 * (z₁ ^ 3 - z₂ ^ 3)
  let b := z₁ ^ 5 * (z₂ ^ 3 - z₀ ^ 3)
  let c := z₂ ^ 5 * (z₀ ^ 3 - z₁ ^ 3)
  have ha : x₀ * a = v := h₀
  have hb : x₁ * b = v := h₁
  have hc : x₂ * c = v := h₂
  have hWeighted : v * (b * c + a * c + a * b) = 0 := by
    linear_combination a * b * c * hx - b * c * ha - a * c * hb - a * b * hc
  have hSum : b * c + a * c + a * b = 0 := (mul_eq_zero.mp hWeighted).resolve_left hv
  have hz₂' : z₂ = -z₀ - z₁ := by linear_combination hz
  have hPoly : q ^ 2 * (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4) = -(b * c + a * c + a * b) := by
    dsimp only [q, s, a, b, c]
    rw [hz₂']
    ring
  rw [hSum, neg_zero] at hPoly
  exact (mul_eq_zero.mp hPoly).imp pow_eq_zero id

end SaariVerification
