import SaariVerification.Newtonian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3900000 in
/-- Three exterior reciprocals at equal-modulus vertices with separated
pair distances cannot have both a large reciprocal sum and a small
ratio of the reciprocal-cube sum to the reciprocal sum. -/
theorem finite_cubic_triangle_exterior_cube_ratio
    (a : ℂ) (ha : a ≠ 0) (x ell : Fin 3 → ℂ) (ρ : ℝ)
    (hNorm : ∀ i, ‖x i‖ = ρ)
    (hSep : ∀ i j, i ≠ j → 5 * ρ / 3 < ‖x i - x j‖)
    (hEq : ∀ i, ell i ^ 2 * (a - x i) = a)
    (hSum : 8 < ‖∑ i, ell i‖) :
    2 < ‖(∑ i, ell i ^ 3) / (∑ i, ell i)‖ := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => ‖ell j‖)
    Finset.univ_nonempty
  let r := ‖ell i‖
  have hmax (j : Fin 3) : ‖ell j‖ ≤ r := hi j (Finset.mem_univ _)
  have hSumLe : ‖∑ j, ell j‖ ≤ 3 * r := by
    calc
      _ ≤ ∑ j, ‖ell j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, r := Finset.sum_le_sum (fun j _ => hmax j)
      _ = _ := by simp [Fin.sum_univ_three]
  have hr : 2 < r := by linarith
  have hNormEq (j : Fin 3) : ‖ell j‖ ^ 2 * ‖a - x j‖ = ‖a‖ := by
    simpa only [norm_mul, norm_pow] using congrArg norm (hEq j)
  have hNZa : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hClose : ‖a - x i‖ < ‖a‖ / 4 := by
    have hEq' : r ^ 2 * ‖a - x i‖ = ‖a‖ := hNormEq i
    have hDistPos : 0 < ‖a - x i‖ := by
      apply Classical.byContradiction
      intro hh
      have hz := le_antisymm (le_of_not_gt hh) (norm_nonneg _)
      rw [hz, mul_zero] at hEq'
      exact (ne_of_gt hNZa) hEq'.symm
    have hLt : 4 < r ^ 2 := by nlinarith
    have hProd := mul_lt_mul_of_pos_right hLt hDistPos
    linarith
  have hRadius : ‖a‖ < 4 * ρ / 3 := by
    have h := norm_add_le (a - x i) (x i)
    rw [sub_add_cancel, hNorm] at h
    linarith
  have hClose' : ‖a - x i‖ < ρ / 3 := by linarith
  have hSmall (j : Fin 3) (hj : j ≠ i) : ‖ell j‖ < 1 := by
    have h := norm_sub_le (a - x j) (a - x i)
    rw [show a - x j - (a - x i) = x i - x j by ring] at h
    have hSep' := hSep i j hj.symm
    have hFar : ‖a‖ < ‖a - x j‖ := by linarith
    have hh := hNormEq j
    apply lt_of_not_ge
    intro hn
    have hPos : 0 < ‖a - x j‖ := hNZa.trans hFar
    have hSq : 1 ≤ ‖ell j‖ ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hn 2
    have hProd := mul_le_mul_of_nonneg_right hSq hPos.le
    rw [one_mul, hh] at hProd
    exact (not_lt_of_ge hProd) hFar
  let σ := Equiv.swap 0 i
  have hσ₀ : σ 0 = i := Equiv.swap_apply_left _ _
  have hσ₁ : σ 1 ≠ i := hσ₀ ▸ σ.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hσ₂ : σ 2 ≠ i := hσ₀ ▸ σ.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hSmall₁ := hSmall (σ 1) hσ₁
  have hSmall₂ := hSmall (σ 2) hσ₂
  have hDen : ‖∑ j, ell j‖ < r + 2 := by
    rw [← Equiv.sum_comp σ ell, Fin.sum_univ_three, hσ₀]
    have hd := (norm_add_le (ell i + ell (σ 1)) (ell (σ 2))).trans
      (add_le_add_right (norm_add_le (ell i) (ell (σ 1))) _)
    change ‖ell i + ell (σ 1) + ell (σ 2)‖ ≤ r + ‖ell (σ 1)‖ + ‖ell (σ 2)‖ at hd
    linarith
  have hr₆ : 6 < r := by linarith
  have hCube₁ : ‖ell (σ 1) ^ 3‖ < 1 := by
    rw [norm_pow]
    simpa using pow_lt_pow_left₀ hSmall₁ (norm_nonneg _) (by decide : 3 ≠ 0)
  have hCube₂ : ‖ell (σ 2) ^ 3‖ < 1 := by
    rw [norm_pow]
    simpa using pow_lt_pow_left₀ hSmall₂ (norm_nonneg _) (by decide : 3 ≠ 0)
  have hNumerator : r ^ 3 - 2 < ‖∑ j, ell j ^ 3‖ := by
    rw [← Equiv.sum_comp σ (fun j => ell j ^ 3), Fin.sum_univ_three, hσ₀]
    let u := ell i ^ 3 + ell (σ 1) ^ 3 + ell (σ 2) ^ 3
    have he := norm_sub_le u (ell (σ 1) ^ 3 + ell (σ 2) ^ 3)
    rw [show u - (ell (σ 1) ^ 3 + ell (σ 2) ^ 3) = ell i ^ 3 by unfold u; ring, norm_pow] at he
    have hLe := norm_add_le (ell (σ 1) ^ 3) (ell (σ 2) ^ 3)
    change r ^ 3 ≤ ‖ell i ^ 3 + ell (σ 1) ^ 3 + ell (σ 2) ^ 3‖ + ‖ell (σ 1) ^ 3 + ell (σ 2) ^ 3‖ at he
    linarith
  have hPoly : 2 * (r + 2) < r ^ 3 - 2 := by
    have h₂ : 36 < r ^ 2 := by nlinarith
    have h₃ := mul_lt_mul_of_pos_right h₂ (by linarith : 0 < r)
    nlinarith
  rw [norm_div]
  apply (lt_div_iff₀ (show 0 < ‖∑ j, ell j‖ by linarith)).mpr
  exact ((mul_lt_mul_of_pos_left hDen (by norm_num : (0 : ℝ) < 2)).trans hPoly).trans hNumerator

/-- The cubic-root triangle is incompatible with the physical bounds
on the two dimensionless conserved quantities once the exterior
coefficient identities hold. -/
theorem finite_cubic_triangle_conserved_values_false
    (a : ℂ) (ha : a ≠ 0) (x ell : Fin 3 → ℂ)
    (hx : x 0 ≠ 0) (hCenter : ∑ i, x i = 0) (hCubes : ∀ i, x i ^ 3 = x 0 ^ 3)
    (hEq : ∀ i, ell i ^ 2 * (a - x i) = a)
    (I U : ℝ) (hI : 54 ≤ I) (hU : 0 ≤ U) (hUI : U ≤ I)
    (hSum : (∑ i, ell i) ^ 2 = ((4 * I / 3 : ℝ) : ℂ))
    (hRatio : (∑ i, ell i ^ 3) / (∑ i, ell i) = ((1 + 2 / 7 * (1 - U / I) : ℝ) : ℂ)) : False := by
  let ρ := ‖x 0‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hx
  have hN (i : Fin 3) : ‖x i‖ = ρ := by
    have h := congrArg norm (hCubes i)
    simp only [norm_pow, ← show ρ = ‖x 0‖ from rfl] at h
    rcases lt_trichotomy ‖x i‖ ρ with h' | h' | h'
    · exact ((ne_of_lt (pow_lt_pow_left₀ h' (norm_nonneg _) (by decide : 3 ≠ 0))) h).elim
    · exact h'
    · exact ((ne_of_lt (pow_lt_pow_left₀ h' hρ.le (by decide : 3 ≠ 0))) h.symm).elim
  have hSep (i j : Fin 3) (hij : i ≠ j) : 5 * ρ / 3 < ‖x i - x j‖ := by
    obtain ⟨k, hki, hkj, hk⟩ :
        ∃ k, i ≠ k ∧ j ≠ k ∧ (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
      have h : ∀ i j : Fin 3, i ≠ j →
          ∃ k, i ≠ k ∧ j ≠ k ∧ (Finset.univ : Finset (Fin 3)) = {i, j, k} := by decide
      exact h i j hij
    have he : x i + x j = -x k := by
      rw [hk, Finset.sum_insert (by simp [hij, hki]), Finset.sum_pair hkj] at hCenter
      linear_combination hCenter
    have h := parallelogram_law_with_norm ℝ (x i) (x j)
    rw [he, norm_neg, hN, hN, hN] at h
    have hSq : (5 * ρ / 3) ^ 2 < ‖x i - x j‖ ^ 2 := by
      nlinarith [sq_pos_of_pos hρ]
    exact lt_of_not_ge (fun hle => (not_lt_of_ge
      (pow_le_pow_left₀ (norm_nonneg (x i - x j)) hle 2)) hSq)
  have hSum' : 8 < ‖∑ i, ell i‖ := by
    have hi : 0 < I := by linarith
    have h := congrArg norm hSum
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    apply lt_of_not_ge
    intro hle
    have hPow := pow_le_pow_left₀ (norm_nonneg (∑ i, ell i)) hle 2
    linarith
  have hUpper : ‖(∑ i, ell i ^ 3) / (∑ i, ell i)‖ ≤ 9 / 7 := by
    have hi : 0 < I := by linarith
    have hU₀ : 0 ≤ U / I := div_nonneg hU hi.le
    have hU₁ : U / I ≤ 1 := (div_le_one hi).mpr hUI
    rw [hRatio, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hLower := finite_cubic_triangle_exterior_cube_ratio a ha x ell ρ hN hSep hEq hSum'
  linarith

/-- The two normalized exterior coefficient identities are impossible
for the conserved quantities of a nonrigid constant-inertia orbit. -/
theorem NewtonianTrajectory.finite_cubic_triangle_physical_values_false
    {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
    (ho : IsOpen times) (hc : IsPreconnected times) (hCenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation)
    (a : ℂ) (ha : a ≠ 0) (x ell : Fin 3 → ℂ) (hx : x 0 ≠ 0)
    (hX : ∑ i, x i = 0) (hCubes : ∀ i, x i ^ 3 = x 0 ^ 3)
    (hEq : ∀ i, ell i ^ 2 * (a - x i) = a) :
    let K := q.moment t₀ * q.potential t₀ ^ 2
    let J := q.potential t₀ * q.angular t₀ ^ 2
    (∑ i, ell i) ^ 2 = ((4 * K / 3 : ℝ) : ℂ) →
    (∑ i, ell i ^ 3) / (∑ i, ell i) = ((1 + 2 / 7 * (1 - J / K) : ℝ) : ℂ) →
    False := by
  intro K J hSum hRatio
  obtain ⟨hJ, hJK⟩ := q.nonrigid_invariant_range ho hc ht₀ hI hn
  exact finite_cubic_triangle_conserved_values_false a ha x ell hx hX hCubes hEq K J
    (q.four_body_invariant_bound hCenter ht₀) hJ hJK.le hSum hRatio

end SaariVerification
