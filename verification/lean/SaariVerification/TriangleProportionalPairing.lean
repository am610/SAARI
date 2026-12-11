import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.FiniteTriangleCenteredReduction

namespace SaariVerification

open scoped BigOperators

/-- Proportional cyclic differences give proportional centered columns. -/
theorem triangle_centered_columns_proportional_of_differences {K : Type*} [Field K] [CharZero K]
    (x y : Fin 3 → K) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (m : K)
    (h : ∀ i, triangleCircularDifferences y i = m * triangleCircularDifferences x i) :
    ∀ i, y i = m * x i := by
  have h0 : y 1 - y 0 = m * (x 1 - x 0) := h 0
  have h1 : y 2 - y 1 = m * (x 2 - x 1) := h 1
  rw [Fin.sum_univ_three] at hx hy
  have ht (i : Fin 3) : 3 * (y i - m * x i) = 0 := by
    fin_cases i
    · change 3 * (y 0 - m * x 0) = 0; linear_combination hy - m * hx - 2 * h0 - h1
    · change 3 * (y 1 - m * x 1) = 0; linear_combination hy - m * hx + h0 - h1
    · change 3 * (y 2 - m * x 2) = 0; linear_combination hy - m * hx + h0 + 2 * h1
  exact fun i => sub_eq_zero.mp ((mul_eq_zero.mp (ht i)).resolve_left (by norm_num))

set_option maxHeartbeats 7300000 in
/-- A proportional noncubic profile has two independent centered
pairings. A zero determinant would make both columns force eigenvectors. -/
theorem triangle_proportional_pairing_determinant_ne_zero {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : ∑ i, (β i)⁻¹ = 0)
    (m : K) (hProp : ∀ i, y i = m * x i) :
    let q := (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹
    let FY := triangleNewtonForce β y
    q ≠ 0 → (y 0 - y 2) * (FY 1 - FY 2) - (y 1 - y 2) * (FY 0 - FY 2) ≠ 0 := by
  intro q FY hq hDet
  have hy : y 0 - y 2 ≠ 0 := by
    have h : β 2 ^ 2 = (x 0 - x 2) * (y 0 - y 2) := hSq 2
    exact right_ne_zero_of_mul (h.symm.trans_ne (pow_ne_zero 2 (hβ 2)))
  have hm : m ≠ 0 := by
    intro hm
    have h0 := hProp 0
    have h2 := hProp 2
    rw [hm, zero_mul] at h0 h2
    exact hy (by rw [h0, h2, sub_self])
  let l := (FY 0 - FY 2) / (y 0 - y 2)
  have h₀ : FY 0 - FY 2 = l * (y 0 - y 2) := (div_mul_cancel₀ _ hy).symm
  have h₁ : FY 1 - FY 2 = l * (y 1 - y 2) := by
    apply mul_left_cancel₀ hy
    linear_combination hDet + (y 1 - y 2) * h₀
  have hF : (∑ i, FY i) = 0 := by
    rw [Fin.sum_univ_three]
    change ((y 1 - y 0) / β 0 ^ 3 + (y 2 - y 0) / β 2 ^ 3) +
      ((y 0 - y 1) / β 0 ^ 3 + (y 2 - y 1) / β 1 ^ 3) +
      ((y 1 - y 2) / β 1 ^ 3 + (y 0 - y 2) / β 2 ^ 3) = 0
    simp only [div_eq_mul_inv]
    ring
  have hYsum := hY
  rw [Fin.sum_univ_three] at hF hYsum
  have hYforce (i : Fin 3) : FY i = l * y i := by
    have h (i : Fin 3) : 3 * (FY i - l * y i) = 0 := by
      fin_cases i
      · change 3 * (FY 0 - l * y 0) = 0; linear_combination hF - l * hYsum + 2 * h₀ - h₁
      · change 3 * (FY 1 - l * y 1) = 0; linear_combination hF - l * hYsum - h₀ + 2 * h₁
      · change 3 * (FY 2 - l * y 2) = 0; linear_combination hF - l * hYsum - h₀ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_left (by norm_num))
  have hXforce (i : Fin 3) : triangleNewtonForce β x i = l * x i := by
    apply mul_left_cancel₀ hm
    have hScale : FY i = m * triangleNewtonForce β x i := by
      fin_cases i
      · change FY 0 = m * triangleNewtonForce β x 0
        simp only [FY, triangleNewtonForce_zero, hProp, div_eq_mul_inv]
        ring
      · change FY 1 = m * triangleNewtonForce β x 1
        simp only [FY, triangleNewtonForce_one, hProp, div_eq_mul_inv]
        ring
      · change FY 2 = m * triangleNewtonForce β x 2
        simp only [FY, triangleNewtonForce_two, hProp, div_eq_mul_inv]
        ring
    have h := hYforce i
    rw [hScale, hProp] at h
    linear_combination h
  have hSquareSum := critical_triangle_squared_lengths_sum_eq_zero β x y hβ hSq hU hX l l hXforce hYforce
  let s := β 0 * β 1 * β 2
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (hβ 0) (hβ 1)) (hβ 2)
  have hIdentity : (∑ i, β i ^ 2) = (q * s) ^ 2 := by
    have hp : q * s = β 0 + β 1 + β 2 := by
      dsimp only [q, s]
      field_simp [hβ 0, hβ 1, hβ 2]
      ring
    have hPair : β 0 * β 1 + β 1 * β 2 + β 2 * β 0 = 0 := by
      have h := hU
      rw [Fin.sum_univ_three] at h
      field_simp [hβ 0, hβ 1, hβ 2] at h
      linear_combination h
    rw [hp, Fin.sum_univ_three]
    linear_combination -2 * hPair
  rw [hIdentity] at hSquareSum
  exact pow_ne_zero 2 (mul_ne_zero hq hs) hSquareSum

end SaariVerification
