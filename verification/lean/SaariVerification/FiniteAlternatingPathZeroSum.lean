import SaariVerification.DifferentialPolynomials

namespace SaariVerification

open Polynomial

set_option maxHeartbeats 4300000 in
/-- A linear second-order relation and a nonzero squared Newtonian force
give two equations for the logarithmic derivative of the end component. -/
theorem critical_path_logarithmic_equations {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (f a C₀ : F) (hf : f ≠ 0) (ha : a ≠ 0) (hC : C₀ ≠ 0) (hConst : D C₀ = 0)
    (hLinear : D (D (f * a)) = -f * D (D a))
    (hSquare : D (D a) ^ 2 * (f * a) ^ 3 = C₀) :
    let g := D f / f
    let H := D (D f) / (2 * f)
    let w := D a / a
    D w = -g * w - H - w ^ 2 ∧
    3 * g * w ^ 2 + (5 * H + g ^ 2 + 2 * D g) * w + g * H + 2 * D H = 0 := by
  intro g H w
  let U := -g * w - H
  have hTwo : (2 : F) ≠ 0 := by norm_num
  have hdf : D f = f * g := by change D f = f * (D f / f); field_simp [hf]
  have hddf : D (D f) = 2 * f * H := by
    change D (D f) = 2 * f * (D (D f) / (2 * f))
    field_simp [hf]
  have hda : D a = a * w := by change D a = a * (D a / a); field_simp [ha]
  have hExpand : 2 * f * D (D a) + 2 * D f * D a + D (D f) * a = 0 := by
    simp only [D.leibniz, map_add, smul_eq_mul] at hLinear
    linear_combination hLinear
  have hdds : D (D a) = U * a := by
    apply mul_left_cancel₀ (mul_ne_zero hTwo hf)
    calc
      _ = -(2 * D f * D a + D (D f) * a) := by linear_combination hExpand
      _ = _ := by rw [hddf, hdf, hda]; dsimp only [U]; ring
  have hRiccati : D w = U - w ^ 2 := by
    change D (D a / a) = U - (D a / a) ^ 2
    rw [D.leibniz_div, smul_eq_mul, hdds]
    field_simp [ha]
    ring
  have hU : U ≠ 0 := by
    intro he
    rw [hdds, he, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul] at hSquare
    exact hC hSquare.symm
  have hBalance : U ^ 2 * f ^ 3 * a ^ 5 = C₀ := by
    rw [hdds, mul_pow, mul_pow] at hSquare
    linear_combination hSquare
  have hLog : 2 * D U + U * (3 * g + 5 * w) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hU (pow_ne_zero 3 hf)) (pow_ne_zero 5 ha))
    rw [mul_zero]
    have hD := congrArg D hBalance
    simp only [hConst, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hD
    have hf' : D f = f * g := hdf
    have ha' : D a = a * w := hda
    rw [hf', ha'] at hD
    linear_combination hD
  have hDU : D U = -(D g * w + g * (U - w ^ 2)) - D H := by
    change D (-g * w - H) = _
    rw [map_sub, D.leibniz, map_neg, hRiccati]
    simp only [smul_eq_mul]
    ring
  rw [hDU] at hLog
  dsimp only [U] at hLog hRiccati
  exact ⟨hRiccati, by linear_combination -hLog⟩

/-- Two displayed equations in one variable give a necessary relation
between their quadratic and cubic coefficients, by eliminating the variable. -/
theorem critical_path_quadratic_cubic_elimination {F : Type*} [CommRing F]
    (a b c d e f g w : F)
    (hQuad : a * w ^ 2 + b * w + c = 0)
    (hCube : d * w ^ 3 + e * w ^ 2 + f * w + g = 0) :
    let l := a * (a * f - d * c) - (a * e - d * b) * b
    let m := a * (a * g) - (a * e - d * b) * c
    a * m ^ 2 - b * m * l + c * l ^ 2 = 0 := by
  intro l m
  have hLin : l * w + m = 0 := by
    dsimp only [l, m]
    linear_combination a ^ 2 * hCube - (a * d * w + (a * e - d * b)) * hQuad
  have hw : l * w = -m := eq_neg_of_add_eq_zero_left hLin
  calc
    _ = a * (l * w) ^ 2 + b * (l * w) * l + c * l ^ 2 := by rw [hw]; ring
    _ = l ^ 2 * (a * w ^ 2 + b * w + c) := by ring
    _ = 0 := by rw [hQuad, mul_zero]

end SaariVerification
