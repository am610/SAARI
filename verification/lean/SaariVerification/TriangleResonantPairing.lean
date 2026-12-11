import SaariVerification.FiniteTransverseTriangleBodyResonance
import SaariVerification.FiniteTransverseTriangleInnerPotential

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4300000 in
/-- The determinant of the two centered pairings factors in terms of
the three edge weights when the circular column has the resonant form. -/
theorem triangle_resonant_pairing_determinant {K : Type*} [Field K] [CharZero K]
    (w y : Fin 3 → K) (m : K) (hy : ∑ i, y i = 0)
    (hEdge : ∀ i, triangleCircularDifferences y i = m * (w i * (w (i + 1) - w (i + 2)))) :
    let f := triangleWeightedForce w y
    (y 0 - y 2) * (f 1 - f 2) - (y 1 - y 2) * (f 0 - f 2) =
      -m ^ 2 * (w 0 - w 1) * (w 0 - w 2) * (w 1 - w 2) * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) := by
  intro f
  let a := m * (w 0 * (w 1 - w 2))
  let b := m * (w 1 * (w 2 - w 0))
  have h₀ : y 1 - y 0 = a := hEdge 0
  have h₁ : y 2 - y 1 = b := hEdge 1
  rw [Fin.sum_univ_three] at hy
  have hy₀ : y 0 = -(2 * a + b) / 3 := (eq_div_iff (by norm_num)).mpr (by linear_combination hy - 2 * h₀ - h₁)
  have hy₁ : y 1 = (a - b) / 3 := (eq_div_iff (by norm_num)).mpr (by linear_combination hy + h₀ - h₁)
  have hy₂ : y 2 = (a + 2 * b) / 3 := (eq_div_iff (by norm_num)).mpr (by linear_combination hy + h₀ + 2 * h₁)
  have hf₀ : f 0 = a * w 0 + (a + b) * w 2 := by
    change (y 1 - y 0) * w 0 + (y 2 - y 0) * w 2 = _
    rw [h₀, show y 2 - y 0 = a + b by linear_combination h₀ + h₁]
  have hf₁ : f 1 = -a * w 0 + b * w 1 := by
    change (y 0 - y 1) * w 0 + (y 2 - y 1) * w 1 = _
    rw [← neg_sub, h₀, h₁]
  have hf₂ : f 2 = -b * w 1 - (a + b) * w 2 := by
    change (y 1 - y 2) * w 1 + (y 0 - y 2) * w 2 = _
    rw [show y 1 - y 2 = -b by linear_combination -h₁,
      show y 0 - y 2 = -(a + b) by linear_combination -h₀ - h₁]
    ring
  rw [hf₀, hf₁, hf₂, hy₀, hy₁, hy₂]
  dsimp only [a, b]
  ring

/-- The independent reciprocal equation keeps the symmetric sum of
the three weight products away from zero. -/
theorem triangle_independent_weight_pair_sum_ne_zero {K : Type*} [Field K] [CharZero K]
    (z : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hSum : ∑ i, z i = 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 →
    z 0 ^ 3 * z 1 ^ 3 + z 0 ^ 3 * z 2 ^ 3 + z 1 ^ 3 * z 2 ^ 3 ≠ 0 := by
  intro q s hProfile h
  have hSum' : z 0 + z 1 + z 2 = 0 := by simpa only [Fin.sum_univ_three] using hSum
  have hEq : z 0 ^ 3 * z 1 ^ 3 + z 0 ^ 3 * z 2 ^ 3 + z 1 ^ 3 * z 2 ^ 3 = q ^ 3 + 3 * s ^ 2 := by
    dsimp only [q, s]
    linear_combination -3 * z 0 * z 1 * z 2 * (z 0 * z 1 + z 1 * z 2 + z 2 * z 0) * hSum'
  have hq : q ^ 3 = -3 * s ^ 2 := by rw [h] at hEq; linear_combination -hEq
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (hz 0) (hz 1)) (hz 2)
  have hBad : 6 * s ^ 4 = 0 := by
    rw [show q ^ 6 = (q ^ 3) ^ 2 by ring, hq] at hProfile
    linear_combination -hProfile
  exact mul_ne_zero (by norm_num : (6 : K) ≠ 0) (pow_ne_zero _ hs) hBad

/-- At either independent profile the two pairings determining
the second plus coefficient are independent. -/
theorem triangle_independent_pairing_determinant_ne_zero {K : Type*} [Field K] [CharZero K]
    (z y : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hZ : ∑ i, z i = 0) (hY : ∑ i, y i = 0)
    (m : K) (hm : m ≠ 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    let w (i : Fin 3) := z i ^ 3
    let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
    let f := triangleWeightedForce w y
    q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 →
    (∀ i, W i ≠ 0) → (∀ i, triangleCircularDifferences y i = m * W i) →
    (y 0 - y 2) * (f 1 - f 2) - (y 1 - y 2) * (f 0 - f 2) ≠ 0 := by
  intro q s w W f hProfile hW hEdge
  have h01 : w 0 - w 1 ≠ 0 := right_ne_zero_of_mul (hW 2)
  have h20 : w 2 - w 0 ≠ 0 := right_ne_zero_of_mul (hW 1)
  have h02 : w 0 - w 2 ≠ 0 := sub_ne_zero.mpr ((sub_ne_zero.mp h20).symm)
  have h12 : w 1 - w 2 ≠ 0 := right_ne_zero_of_mul (hW 0)
  have hSum : w 0 * w 1 + w 0 * w 2 + w 1 * w 2 ≠ 0 :=
    triangle_independent_weight_pair_sum_ne_zero z hz hZ hProfile
  rw [triangle_resonant_pairing_determinant w y m hY hEdge]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hm)) h01) h02) h12) hSum

end SaariVerification
