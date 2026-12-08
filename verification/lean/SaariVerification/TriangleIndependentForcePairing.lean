import SaariVerification.TriangleResonantPairing
import SaariVerification.TriangleReciprocalPowerSums

namespace SaariVerification

open scoped BigOperators

/-- The cyclic force on the resonant column is diagonal on each edge
with a multiplier expressed in the other two edge weights. -/
theorem triangle_resonant_cyclic_force {K : Type*} [Field K]
    (w : Fin 3 → K) (hw : ∀ i, w i ≠ 0) (m : K) (i : Fin 3) :
    let W (j : Fin 3) := m * (w j * (w (j + 1) - w (j + 2)))
    triangleCyclicWeightedForce w W i =
      (-w i - (w 0 + w 1 + w 2) + w (i + 1) * w (i + 2) / w i) * W i := by
  intro W
  have h (a b c : K) (ha : a ≠ 0) :
      -(a * (m * (a * (b - c))) + a * (m * (a * (b - c)))) +
          b * (m * (b * (c - a))) + c * (m * (c * (a - b))) =
        (-a - (a + b + c) + b * c / a) * (m * (a * (b - c))) := by
    field_simp [ha]
    ring
  fin_cases i
  · exact h (w 0) (w 1) (w 2) (hw 0)
  · have hsum : w 1 + w 2 + w 0 = w 0 + w 1 + w 2 := by ring
    have hEq := h (w 1) (w 2) (w 0) (hw 1)
    rw [hsum] at hEq
    exact hEq
  · have hsum : w 2 + w 0 + w 1 = w 0 + w 1 + w 2 := by ring
    have hEq := h (w 2) (w 0) (w 1) (hw 2)
    rw [hsum] at hEq
    exact hEq

set_option maxHeartbeats 10500000 in
/-- The leading Newtonian force pairing on an independent profile
reduces to a symmetric rational function of the three reciprocal roots. -/
theorem triangle_independent_force_pairing_eq {K : Type*} [Field K] [CharZero K]
    (z x y : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hZ : ∑ i, z i = 0) (m : K)
    (hSq : ∀ i, (z i)⁻¹ ^ 2 = triangleCircularDifferences x i * triangleCircularDifferences y i) :
    let w (i : Fin 3) := z i ^ 3
    (∀ i, triangleCircularDifferences y i = m * (w i * (w (i + 1) - w (i + 2)))) →
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    let Fx := triangleWeightedForce w x
    let Fy := triangleWeightedForce w y
    (∑ i, Fx i * Fy i) = -q ^ 2 * (q ^ 3 + 3 * s ^ 2) / s ^ 2 := by
  intro w hY q s Fx Fy
  let β (i : Fin 3) := (z i)⁻¹
  let W (i : Fin 3) := m * (w i * (w (i + 1) - w (i + 2)))
  let S := w 0 + w 1 + w 2
  have hw (i : Fin 3) : w i ≠ 0 := pow_ne_zero _ (hz i)
  have hy : triangleCircularDifferences y = W := funext hY
  have hFy (i : Fin 3) : triangleCircularDifferences Fy i =
      (-w i - S + w (i + 1) * w (i + 2) / w i) * triangleCircularDifferences y i := by
    dsimp only [Fy]
    rw [triangle_body_force_cyclic_difference, hy]
    exact triangle_resonant_cyclic_force w hw m i
  have hFx : triangleNewtonForce β x = Fx := by
    funext i
    fin_cases i <;> simp only [Fx, triangleNewtonForce, triangleWeightedForce, β, w,
      div_eq_mul_inv, inv_pow, inv_inv]
  have hk (i : Fin 3) : (β i)⁻¹ ^ 3 = w i := by dsimp only [β, w]; rw [inv_inv]
  have hRaw := triangle_newton_force_circular_pairing β Fy x
  simp only [hk, hFx] at hRaw
  have hProd (i : Fin 3) : z i * z (i + 1) * z (i + 2) = s := by
    fin_cases i
    · rfl
    · change z 1 * z 2 * z 0 = z 0 * z 1 * z 2; ring
    · change z 2 * z 0 * z 1 = z 0 * z 1 * z 2; ring
  have hWeight (i : Fin 3) : w i * (z i)⁻¹ ^ 2 = z i := by
    calc
      _ = z i * (z i * (z i)⁻¹) ^ 2 := by dsimp only [w]; ring
      _ = _ := by rw [mul_inv_cancel₀ (hz i), one_pow, mul_one]
  have hBlock (i : Fin 3) : z i * (w (i + 1) * w (i + 2) / w i) = s ^ 3 * (z i)⁻¹ ^ 5 := by
    rw [← hProd i]
    dsimp only [w]
    field_simp [hz i]
    ring
  have hTerm (i : Fin 3) : w i * triangleCircularDifferences Fy i * triangleCircularDifferences x i =
      -(z i ^ 4) - z i * S + s ^ 3 * (z i)⁻¹ ^ 5 := by
    rw [hFy]
    calc
      _ = (-w i - S + w (i + 1) * w (i + 2) / w i) *
          (w i * (triangleCircularDifferences x i * triangleCircularDifferences y i)) := by ring
      _ = -(z i ^ 4) - z i * S + s ^ 3 * (z i)⁻¹ ^ 5 := by
        rw [← hSq i, hWeight, add_mul, mul_comm (w (i + 1) * w (i + 2) / w i), hBlock]
        dsimp only [w]
        ring
  have hSwap : (∑ i, Fy i * Fx i) = ∑ i, Fx i * Fy i :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [hTerm] at hRaw
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hZ, zero_mul, sub_zero, ← Finset.mul_sum, hSwap] at hRaw
  have h4 : (∑ i, z i ^ 4) = 2 * q ^ 2 := by
    have h := hZ
    rw [Fin.sum_univ_three] at h ⊢
    have h2 : z 2 = -z 0 - z 1 := by linear_combination h
    dsimp only [q]
    rw [h2]
    ring
  have h5 : (∑ i, (z i)⁻¹ ^ 5) = (q / s) ^ 5 + 5 * s⁻¹ * (q / s) ^ 2 :=
    triangle_sum_inverse_fifth z hz hZ
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (hz 0) (hz 1)) (hz 2)
  rw [h4, h5] at hRaw
  have hResult : (∑ i, Fx i * Fy i) = 2 * q ^ 2 - s ^ 3 * ((q / s) ^ 5 + 5 * s⁻¹ * (q / s) ^ 2) := by
    linear_combination hRaw
  rw [hResult]
  clear_value q s
  field_simp [hs]
  ring

/-- The leading force pairing, hence the finite inner potential,
is nonzero on both independent-column reciprocal profiles. -/
theorem triangle_independent_force_pairing_ne_zero {K : Type*} [Field K] [CharZero K]
    (z x y : Fin 3 → K) (hz : ∀ i, z i ≠ 0) (hZ : ∑ i, z i = 0) (m : K)
    (hSq : ∀ i, (z i)⁻¹ ^ 2 = triangleCircularDifferences x i * triangleCircularDifferences y i) :
    let w (i : Fin 3) := z i ^ 3
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    let Fx := triangleWeightedForce w x
    let Fy := triangleWeightedForce w y
    (∀ i, triangleCircularDifferences y i = m * (w i * (w (i + 1) - w (i + 2)))) →
    q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 → (∑ i, Fx i * Fy i) ≠ 0 := by
  intro w q s Fx Fy hY hP
  have hs : s ≠ 0 := mul_ne_zero (mul_ne_zero (hz 0) (hz 1)) (hz 2)
  have hq : q ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (6 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
      mul_zero, zero_mul, zero_add, zero_add] at hP
    exact mul_ne_zero (by norm_num : (9 : K) ≠ 0) (pow_ne_zero _ hs) hP
  have hQ : q ^ 3 + 3 * s ^ 2 ≠ 0 := by
    intro h
    have hq' : q ^ 3 = -3 * s ^ 2 := by linear_combination h
    rw [show q ^ 6 = (q ^ 3) ^ 2 by ring, hq'] at hP
    have hBad : 6 * s ^ 4 = 0 := by linear_combination -hP
    exact mul_ne_zero (by norm_num : (6 : K) ≠ 0) (pow_ne_zero _ hs) hBad
  rw [triangle_independent_force_pairing_eq z x y hz hZ m hSq hY]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq)) hQ) (pow_ne_zero _ hs)

end SaariVerification
