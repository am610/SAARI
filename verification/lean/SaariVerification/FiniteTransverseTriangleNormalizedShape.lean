import SaariVerification.FiniteTransverseTriangleProfiles
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace SaariVerification

open Polynomial
open scoped BigOperators

private theorem ground_value_of_polynomial_root {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (x : K) (P : k[X]) (hP : P ≠ 0) (hRoot : aeval x P = 0) :
    x ∈ (algebraMap k K).range := by
  have hAlg : IsAlgebraic k x := ⟨P, hP, hRoot⟩
  let F := IntermediateField.adjoin k ({x} : Set K)
  letI : Algebra.IsAlgebraic k F := IntermediateField.isAlgebraic_adjoin_simple hAlg.isIntegral
  have hF : F = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F
  have hx : x ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)
  rw [hF] at hx
  exact IntermediateField.mem_bot.mp hx

set_option maxHeartbeats 4500000 in
/-- The two noncubic reciprocal equations give the normalized golden
and independent-column polynomials on the second reciprocal ratio. -/
theorem transverse_triangle_normalized_reciprocal_polynomial {K : Type*}
    [Field K] (z : Fin 3 → K) (hz₀ : z 0 ≠ 0) (hz : ∑ i, z i = 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    let r := z 1 / z 0
    let A := 1 + r + r ^ 2
    let B := r * (1 + r)
    (q ^ 3 + 8 * s ^ 2 = 0 → -A ^ 3 + 8 * B ^ 2 = 0) ∧
      (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 → (A ^ 3 - 4 * B ^ 2) ^ 2 - 7 * B ^ 4 = 0) := by
  intro q s r A B
  have h₁ : z 1 = z 0 * r := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hz₀).symm
  have h₂ : z 2 = -(z 0 * (1 + r)) := by
    rw [Fin.sum_univ_three, h₁] at hz
    linear_combination hz
  have hq : q = -(z 0 ^ 2 * A) := by
    dsimp only [q, A]
    rw [h₁, h₂]
    ring
  have hs : s = -(z 0 ^ 3 * B) := by
    dsimp only [s, B]
    rw [h₁, h₂]
    ring
  constructor
  · intro h
    have he : (z 0) ^ 6 * (-A ^ 3 + 8 * B ^ 2) = 0 := by
      rw [hq, hs] at h
      linear_combination h
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz₀)
  · intro h
    have he : (z 0) ^ 12 * ((A ^ 3 - 4 * B ^ 2) ^ 2 - 7 * B ^ 4) = 0 := by
      rw [hq, hs] at h
      linear_combination h
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz₀)

set_option maxHeartbeats 5500000 in
/-- On either noncubic profile, all leading reciprocal ratios belong
to the algebraically closed ground field. -/
theorem transverse_triangle_noncubic_reciprocal_ratios_ground {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (z : Fin 3 → K) (hz₀ : z 0 ≠ 0) (hz : ∑ i, z i = 0) :
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    (q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0) →
    ∀ i, z i / z 0 ∈ (algebraMap k K).range := by
  intro q s h
  let r := z 1 / z 0
  let A : k[X] := 1 + X + X ^ 2
  let B : k[X] := X * (1 + X)
  let P : k[X] := -A ^ 3 + 8 * B ^ 2
  let Q : k[X] := (A ^ 3 - 4 * B ^ 2) ^ 2 - 7 * B ^ 4
  have hP : P ≠ 0 := by
    intro he
    have h0 := congrArg (eval (0 : k)) he
    simp [P, A, B] at h0
  have hQ : Q ≠ 0 := by
    intro he
    have h0 := congrArg (eval (0 : k)) he
    simp [Q, A, B] at h0
  have hE := transverse_triangle_normalized_reciprocal_polynomial z hz₀ hz
  have hr : r ∈ (algebraMap k K).range := by
    rcases h with h | h
    · apply ground_value_of_polynomial_root r P hP
      simpa only [P, A, B, map_add, map_mul, map_pow, map_neg, map_one, aeval_X, map_ofNat] using hE.1 h
    · apply ground_value_of_polynomial_root r Q hQ
      simpa only [Q, A, B, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, map_ofNat] using hE.2 h
  obtain ⟨c, hc⟩ := hr
  have h₂ : z 2 / z 0 = -1 - r := by
    rw [Fin.sum_univ_three] at hz
    have hZ : z 2 = -z 0 - z 1 := by linear_combination hz
    rw [hZ, sub_div, neg_div, div_self hz₀]
  intro i
  fin_cases i
  · exact ⟨1, by rw [map_one]; exact (div_self hz₀).symm⟩
  · exact ⟨c, hc⟩
  · exact ⟨-1 - c, by rw [map_sub, map_neg, map_one, hc]; exact h₂.symm⟩

set_option maxHeartbeats 7400000 in
/-- Once the reciprocal ratios are fixed over the ground field, the
zero sums of the circular differences force both column ratios to be
algebraic over the same field. -/
theorem transverse_triangle_circular_ratios_ground {k K : Type*}
    [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (z x y : Fin 3 → K) (hz : ∀ i, z i ≠ 0)
    (hRatios : ∀ i, z i / z 0 ∈ (algebraMap k K).range)
    (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0) (hSq : ∀ i, (z i)⁻¹ ^ 2 = x i * y i) :
    ∀ i, x i / x 0 ∈ (algebraMap k K).range := by
  let f := algebraMap k K
  have hx (i : Fin 3) : x i ≠ 0 := left_ne_zero_of_mul
    ((hSq i).symm.trans_ne (pow_ne_zero 2 (inv_ne_zero (hz i))))
  obtain ⟨c, hc⟩ := hRatios 1
  obtain ⟨d, hd⟩ := hRatios 2
  let A : k := c⁻¹ ^ 2
  let B : k := d⁻¹ ^ 2
  have hA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (fun he =>
    (div_ne_zero (hz 1) (hz 0)) (hc.symm.trans (by rw [he, map_zero]))))
  let r := x 1 / x 0
  have hx₁ : x 1 = x 0 * r := by rw [mul_comm]; exact (div_mul_cancel₀ _ (hx 0)).symm
  have hx₂ : x 2 = x 0 * (-1 - r) := by
    rw [Fin.sum_univ_three, hx₁] at hX
    linear_combination hX
  have hNormalized (i : Fin 3) : z 0 ^ 2 * (x i * y i) = (z i / z 0)⁻¹ ^ 2 := by
    rw [← hSq i, inv_div, div_eq_mul_inv, mul_pow]
  let μ := z 0 ^ 2 * x 0
  have hY₀ : μ * y 0 = 1 := by
    have h := hNormalized 0
    rw [div_self (hz 0), inv_one, one_pow] at h
    dsimp only [μ]
    linear_combination h
  have hY₁ : r * (μ * y 1) = f A := by
    have h := hNormalized 1
    rw [hx₁, ← hc] at h
    dsimp only [μ, A]
    rw [map_pow f, map_inv₀ f]
    linear_combination h
  have hY₂ : (-1 - r) * (μ * y 2) = f B := by
    have h := hNormalized 2
    rw [hx₂, ← hd] at h
    dsimp only [μ, B]
    rw [map_pow f, map_inv₀ f]
    linear_combination h
  have hSum : μ * y 0 + μ * y 1 + μ * y 2 = 0 := by
    rw [Fin.sum_univ_three] at hY
    linear_combination μ * hY
  have hRoot : r ^ 2 + (1 + f A - f B) * r + f A = 0 := by
    linear_combination r * (1 + r) * hSum - r * (1 + r) * hY₀ - (1 + r) * hY₁ + r * hY₂
  let P : k[X] := X ^ 2 + C (1 + A - B) * X + C A
  have hP : P ≠ 0 := by
    intro he
    have h0 := congrArg (eval (0 : k)) he
    exact hA (by simpa [P] using h0)
  have hE : aeval r P = 0 := by
    simpa only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, map_sub, map_one] using hRoot
  obtain ⟨e, he⟩ := ground_value_of_polynomial_root r P hP hE
  intro i
  fin_cases i
  · exact ⟨1, by rw [map_one]; exact (div_self (hx 0)).symm⟩
  · exact ⟨e, he⟩
  · refine ⟨-1 - e, ?_⟩
    change algebraMap k K (-1 - e) = x 2 / x 0
    rw [map_sub, map_neg, map_one, he, hx₂, mul_comm, mul_div_cancel_right₀ _ (hx 0)]

end SaariVerification
