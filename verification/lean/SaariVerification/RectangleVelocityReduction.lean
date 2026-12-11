import SaariVerification.Rectangles
import SaariVerification.VelocityFirstPotentialTest

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- Corners are listed counterclockwise starting at the positive corner. -/
def rectangleX {R : Type*} [Neg R] (x : R) : Fin 4 → R := ![x, -x, -x, x]

def rectangleY {R : Type*} [Neg R] (y : R) : Fin 4 → R := ![y, y, -y, -y]

def rectangleSign {R : Type*} [One R] [Neg R] : Fin 4 → R := ![1, -1, 1, -1]

/-- Horizontal, vertical and diagonal reciprocals in the corner order. -/
def rectangleReciprocal {R : Type*} [Zero R] (h k g : R) : Fin 4 × Fin 4 → R :=
  fun e => (![![0, h, g, k], ![h, 0, k, g], ![g, k, 0, h], ![k, g, h, 0]] :
    Fin 4 → Fin 4 → R) e.1 e.2

private theorem centered_rectangle_column_modes {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (v : Fin 4 → ℂ) (hv : ∑ i, v i = 0) :
    ∃ a b p : ℂ, ∀ i, v i = a * rectangleX x i + b * rectangleY y i + p * rectangleSign i := by
  let α := (v 0 - v 1 - v 2 + v 3) / 4
  let β := (v 0 + v 1 - v 2 - v 3) / 4
  let γ := (v 0 - v 1 + v 2 - v 3) / 4
  refine ⟨α / x, β / y, γ, ?_⟩
  intro i
  simp only [Fin.sum_univ_four] at hv
  have hX : (α / x) * x = α := div_mul_cancel₀ _ hx
  have hY : (β / y) * y = β := div_mul_cancel₀ _ hy
  have hX' : (α / x) * -x = -α := by rw [mul_neg, hX]
  have hY' : (β / y) * -y = -β := by rw [mul_neg, hY]
  fin_cases i
  · change v 0 = (α / x) * x + (β / y) * y + γ * 1
    rw [hX, hY, mul_one]
    dsimp only [α, β, γ]
    linear_combination (1 / 4 : ℂ) * hv
  · change v 1 = (α / x) * -x + (β / y) * y + γ * -1
    rw [hX', hY, mul_neg, mul_one]
    dsimp only [α, β, γ]
    linear_combination (1 / 4 : ℂ) * hv
  · change v 2 = (α / x) * -x + (β / y) * -y + γ * 1
    rw [hX', hY', mul_one]
    dsimp only [α, β, γ]
    linear_combination (1 / 4 : ℂ) * hv
  · change v 3 = (α / x) * x + (β / y) * -y + γ * -1
    rw [hX, hY', mul_neg, mul_one]
    dsimp only [α, β, γ]
    linear_combination (1 / 4 : ℂ) * hv

private theorem rectangle_reduced_coefficients (x y h k g a b c d p q : ℂ) :
    let X := rectangleX x
    let Y := rectangleY y
    let u (i : Fin 4) := a * X i + b * Y i + p * rectangleSign i
    let v (i : Fin 4) := c * X i + d * Y i + q * rectangleSign i
    let w := rectangleReciprocal h k g
    (∑ i, (X i * u i + Y i * v i)) = 4 * (x ^ 2 * a + y ^ 2 * d) ∧
    (∑ i, ∑ j, -((X i - X j) * (u i - u j) + (Y i - Y j) * (v i - v j)) * w (i, j) ^ 3) =
      -16 * (x ^ 2 * a * h ^ 3 + y ^ 2 * d * k ^ 3 + (x ^ 2 * a + y ^ 2 * d) * g ^ 3) := by
  intro X Y u v w
  constructor <;>
    simp [Fin.sum_univ_four, X, Y, u, v, w, rectangleX, rectangleY, rectangleReciprocal, rectangleSign] <;> ring

/-- The radial condition and the first potential jet remove both
diagonal velocity modes at a nonsquare rectangle. The remaining four
modes are the variables used by the rectangle coefficient calculation. -/
theorem rectangle_velocity_has_four_modes {x y h k g : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hDistinct : h ^ 3 ≠ k ^ 3) (w : VelocityIndex (Fin 4) → ℂ)
    (hCentered : ∀ a : Fin 2, ∑ i, w (a, i) = 0)
    (hRadial : ∑ i, (rectangleX x i * w (0, i) + rectangleY y i * w (1, i)) = 0)
    (hJet : (∑ i, ∑ j, -((rectangleX x i - rectangleX x j) * (w (0, i) - w (0, j)) +
      (rectangleY y i - rectangleY y j) * (w (1, i) - w (1, j))) *
        (rectangleReciprocal h k g (i, j)) ^ 3) = 0) :
    ∃ b c p q : ℂ, ∀ i : Fin 4,
      w (0, i) = b * rectangleY y i + p * rectangleSign i ∧
      w (1, i) = c * rectangleX x i + q * rectangleSign i := by
  obtain ⟨a, b, p, hu⟩ := centered_rectangle_column_modes hx hy _ (hCentered 0)
  obtain ⟨c, d, q, hv⟩ := centered_rectangle_column_modes hx hy _ (hCentered 1)
  obtain ⟨hR, hJ⟩ := rectangle_reduced_coefficients x y h k g a b c d p q
  simp_rw [hu, hv] at hRadial hJet
  rw [hR] at hRadial
  rw [hJ] at hJet
  have hRadial' := (mul_eq_zero.mp hRadial).resolve_left (by norm_num)
  have hJet' := (mul_eq_zero.mp hJet).resolve_left (by norm_num)
  rw [hRadial', zero_mul, add_zero] at hJet'
  have hD : x ^ 2 * a * (h ^ 3 - k ^ 3) = 0 := by
    linear_combination hJet' - k ^ 3 * hRadial'
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp hD).resolve_right (sub_ne_zero.mpr hDistinct))).resolve_left
    (pow_ne_zero 2 hx)
  have hd : d = 0 := by
    rw [ha, mul_zero, zero_add] at hRadial'
    exact (mul_eq_zero.mp hRadial').resolve_left (pow_ne_zero 2 hy)
  exact ⟨b, c, p, q, fun i => ⟨by simpa only [ha, zero_mul, zero_add] using hu i,
    by simpa only [hd, zero_mul, add_zero] using hv i⟩⟩

end

end SaariVerification.NewtonianTrajectory
