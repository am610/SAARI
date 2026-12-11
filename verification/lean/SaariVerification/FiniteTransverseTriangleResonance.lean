import SaariVerification.FiniteTransverseTriangleProfiles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3000000 in
/-- The common resonant correction pairs the circular wedge with the
cyclic differences of the three edge weights. -/
theorem triangle_resonance_weight_relation {K : Type*} [Field K]
    (k x y : Fin 3 → K) (hy₀ : ∀ i, y i ≠ 0)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    let force (u : Fin 3 → K) (i : Fin 3) :=
      -2 * k i * u i + k (i + 1) * u (i + 1) + k (i + 2) * u (i + 2)
    let correction (i : Fin 3) := 2 * k i * (y i * force x i - x i * force y i) / y i
    let wedge := y 0 * x 1 - x 0 * y 1
    (∀ i, correction i = correction 0) →
    ∀ i, (2 * wedge) * (k i * (k (i + 1) - k (i + 2))) = correction 0 * y i := by
  intro force correction wedge hCorrection i
  simp only [Fin.sum_univ_three] at hx hy
  have hx₂ : x 2 = -x 0 - x 1 := by linear_combination hx
  have hy₂ : y 2 = -y 0 - y 1 := by linear_combination hy
  have hMixed (i : Fin 3) : y i * force x i - x i * force y i =
      (k (i + 1) - k (i + 2)) * wedge := by
    fin_cases i
    · change y 0 * (-2 * k 0 * x 0 + k 1 * x 1 + k 2 * x 2) -
        x 0 * (-2 * k 0 * y 0 + k 1 * y 1 + k 2 * y 2) = (k 1 - k 2) * wedge
      rw [hx₂, hy₂]
      dsimp only [wedge]
      ring
    · change y 1 * (-2 * k 1 * x 1 + k 2 * x 2 + k 0 * x 0) -
        x 1 * (-2 * k 1 * y 1 + k 2 * y 2 + k 0 * y 0) = (k 2 - k 0) * wedge
      rw [hx₂, hy₂]
      dsimp only [wedge]
      ring
    · change y 2 * (-2 * k 2 * x 2 + k 0 * x 0 + k 1 * x 1) -
        x 2 * (-2 * k 2 * y 2 + k 0 * y 0 + k 1 * y 1) = (k 0 - k 1) * wedge
      rw [hx₂, hy₂]
      dsimp only [wedge]
      ring
  calc
    _ = 2 * k i * (y i * force x i - x i * force y i) := by rw [hMixed i]; ring
    _ = correction i * y i := (div_mul_cancel₀ _ (hy₀ i)).symm
    _ = _ := by rw [hCorrection i]

set_option maxHeartbeats 3800000 in
/-- Cancellation of the first resonant force coefficient restricts the
leading signed reciprocals to the four finite nontrue triangle profiles. -/
theorem transverse_triangle_reciprocal_profiles_of_force_resonance {K : Type*}
    [Field K] [CharZero K] (z x y : Fin 3 → K) (hz₀ : ∀ i, z i ≠ 0)
    (hz : (∑ i, z i) = 0) (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (z i)⁻¹ ^ 2 = x i * y i) :
    let k (i : Fin 3) := z i ^ 3
    let force (u : Fin 3 → K) (i : Fin 3) :=
      -2 * k i * u i + k (i + 1) * u (i + 1) + k (i + 2) * u (i + 2)
    let correction (i : Fin 3) := 2 * k i * (y i * force x i - x i * force y i) / y i
    (∀ i, correction i = correction 0) →
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    q = 0 ∨ q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 := by
  intro k force correction hCorrection q s
  simp only [Fin.sum_univ_three] at hx hy hz
  have hx₀ (i : Fin 3) : x i ≠ 0 := left_ne_zero_of_mul
    (fun h => pow_ne_zero 2 (inv_ne_zero (hz₀ i)) ((hSq i).trans h))
  have hy₀ (i : Fin 3) : y i ≠ 0 := right_ne_zero_of_mul
    (fun h => pow_ne_zero 2 (inv_ne_zero (hz₀ i)) ((hSq i).trans h))
  have hx₂ : x 2 = -x 0 - x 1 := by linear_combination hx
  have hy₂ : y 2 = -y 0 - y 1 := by linear_combination hy
  let wedge := y 0 * x 1 - x 0 * y 1
  by_cases hW : wedge = 0
  · let μ := y 0 / x 0
    have hy0 : y 0 = μ * x 0 := (div_mul_cancel₀ _ (hx₀ 0)).symm
    have hy1 : y 1 = μ * x 1 := by
      apply mul_left_cancel₀ (hx₀ 0)
      calc
        _ = y 0 * x 1 := (sub_eq_zero.mp hW).symm
        _ = _ := by rw [hy0]; ring
    have hy2 : y 2 = μ * x 2 := by rw [hy₂, hx₂, hy0, hy1]; ring
    have hProd (i : Fin 3) (he : y i = μ * x i) : (z i)⁻¹ ^ 2 = μ * x i ^ 2 := by
      rw [hSq i, he]
      ring
    exact (transverse_triangle_proportional_reciprocal_profile (z 0) (z 1) (z 2)
      (x 0) (x 1) (x 2) μ (hz₀ 0) (hz₀ 1) (hz₀ 2) hz hx
      (hProd 0 hy0) (hProd 1 hy1) (hProd 2 hy2)).imp id Or.inl
  let a := 2 * wedge
  let e := correction 0
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) hW
  have hRelation (i : Fin 3) : a * (k i * (k (i + 1) - k (i + 2))) = e * y i :=
    triangle_resonance_weight_relation k x y hy₀
      (by rwa [Fin.sum_univ_three]) (by rwa [Fin.sum_univ_three]) hCorrection i
  have hProfile (i : Fin 3) : x i * (z i ^ 5 * (k (i + 1) - k (i + 2))) = e / a := by
    apply (eq_div_iff ha).mpr
    have hUnit : z i ^ 2 * (z i)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hz₀ i), one_pow]
    calc
      _ = z i ^ 2 * x i * (a * (k i * (k (i + 1) - k (i + 2)))) := by
        have hk : k i = z i ^ 3 := rfl
        rw [hk]
        ring
      _ = e * (z i ^ 2 * (x i * y i)) := by rw [hRelation i]; ring
      _ = e := by rw [← hSq i, hUnit, mul_one]
  exact (transverse_triangle_independent_reciprocal_profile (z 0) (z 1) (z 2)
    (x 0) (x 1) (x 2) (e / a) (hz₀ 0) (hz₀ 1) (hz₀ 2) (hx₀ 1) (hx₀ 2)
    hz hx (hProfile 0) (hProfile 1) (hProfile 2)).imp id Or.inr

end SaariVerification
