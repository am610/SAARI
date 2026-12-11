import Saari.EqualMassDimOne.Local
import Mathlib.RingTheory.Nullstellensatz

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d = 1 & 2`): Order-`1/2` Nontrue Triangle Leading-Profile Resonance & Cubic-Root (`q = 0`) Exclusion (`0 sorry`)

Formalizes `saari_equal_mass.tex` Section 9 (`lines 4263–4422`) over arbitrary
`{κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]`:
1. `exists_complex_zero_of_aeval_zero`: Hilbert Nullstellensatz transfer of finite polynomial
   vanishing over `ℂ` from any `ℂ`-algebra field `κ` to `ℂ`.
2. `finite_triangle_distinct_clearing`, `finite_triangle_degenerate_clearing`, and
   `finite_triangle_cubic_root_exclusion_complex` (`no_cubic_root_over_alg_C`).
3. `FiniteInertialLaurentModel.IsNontrueTriangle`: Branch B (`m_t = 2`, order-`1/2` nontrue
   triangle on `{0, 1, 2}` with exterior body `3`), cyclic first-correction resonance at `[z⁻²]`,
   exclusion of the cubic-root profile `q = 0`, and reduction (`golden_or_indep_profile`) to either
   the Golden-Ratio collinear-column profile (`α² - α - 1 = 0`, `W = 0`) or the Independent
   degree-`12` profile (`((1 + α + α²)³ - 4 α² (1 + α)²)² - 7 α⁴ (1 + α)⁴ = 0`, `W ≠ 0`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Algebraic Clearing Identities, Nullstellensatz Transfer, & Cubic-Root (`q = 0`) Exclusion -/

/-- **Hilbert Nullstellensatz Transfer from Any `ℂ`-Algebra Field `κ` to `ℂ` (`0 sorry`):**
If a set `S` of polynomials over `ℂ` in `σ` (`[Finite σ]`) has a common zero `v : σ → κ` in a
`ℂ`-algebra field `κ`, then `S` has a common zero `x : σ → ℂ` in `ℂ`. -/
theorem exists_complex_zero_of_aeval_zero {σ : Type*} [Finite σ]
    (S : Set (MvPolynomial σ ℂ)) {κ : Type*} [Field κ] [Algebra ℂ κ]
    (v : σ → κ) (hv : ∀ p ∈ S, MvPolynomial.aeval v p = 0) :
    ∃ x : σ → ℂ, ∀ p ∈ S, MvPolynomial.eval x p = 0 := by
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span S
  by_contra hno
  push Not at hno
  have hempty : MvPolynomial.zeroLocus ℂ I = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨p, hpS, hpx⟩ := hno x
    have hmem : p ∈ I := Ideal.subset_span hpS
    have hx' : MvPolynomial.aeval x p = 0 := hx p hmem
    rw [MvPolynomial.aeval_eq_eval] at hx'
    exact hpx hx'
  have hrad : I.radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hempty,
        MvPolynomial.vanishingIdeal_empty]
  have h1_rad : (1 : MvPolynomial σ ℂ) ∈ I.radical := by rw [hrad]; trivial
  rcases h1_rad with ⟨n, hn⟩
  rw [one_pow] at hn
  let ev : MvPolynomial σ ℂ →ₐ[ℂ] κ := MvPolynomial.aeval v
  have hle : I ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    exact hv p hp
  have h10 : (1 : κ) = 0 := by
    have hk := hle hn
    simp [ev] at hk
  exact one_ne_zero h10

/-- **Finite-Triangle Distinct-Cube Clearing Identity (`saari_equal_mass.tex:4299–4303`):** -/
theorem finite_triangle_distinct_clearing {R : Type*} [CommRing R]
    {z₁ z₂ z₃ : R} (hsum : z₁ + z₂ + z₃ = 0) :
    let k₁ := z₁ ^ 3
    let k₂ := z₂ ^ 3
    let k₃ := z₃ ^ 3
    let q := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
    let s := z₁ * z₂ * z₃
    z₂ ^ 5 * z₃ ^ 5 * (k₃ - k₁) * (k₁ - k₂) +
      z₃ ^ 5 * z₁ ^ 5 * (k₁ - k₂) * (k₂ - k₃) +
      z₁ ^ 5 * z₂ ^ 5 * (k₂ - k₃) * (k₃ - k₁) =
      -(q ^ 2 * (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4)) := by
  have hz₃ : z₃ = -(z₁ + z₂) := eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  dsimp only
  subst hz₃
  ring

/-- **Finite-Triangle Degenerate-Heron Clearing Identity (`saari_equal_mass.tex:4304–4307`):** -/
theorem finite_triangle_degenerate_clearing {R : Type*} [CommRing R]
    {z₁ z₂ z₃ : R} (hsum : z₁ + z₂ + z₃ = 0) :
    let q := z₁ * z₂ + z₂ * z₃ + z₃ * z₁
    let s := z₁ * z₂ * z₃
    2 * ((z₂ * z₃) ^ 4 + (z₃ * z₁) ^ 4 + (z₁ * z₂) ^ 4) -
      ((z₂ * z₃) ^ 2 + (z₃ * z₁) ^ 2 + (z₁ * z₂) ^ 2) ^ 2 =
      q * (q ^ 3 + 8 * s ^ 2) := by
  have hz₃ : z₃ = -(z₁ + z₂) := eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  dsimp only
  subst hz₃
  ring

/-- **Finite-Triangle Cubic-Root (`q = 0`) Norm Exclusion (`saari_equal_mass.tex:4404–4419`):** -/
theorem finite_triangle_cubic_root_exclusion
    {J K ρ : ℝ} {a : ℂ} {x lam : Fin 3 → ℂ}
    (hJ_nn : 0 ≤ J) (hK54 : 54 ≤ K)
    (hρ_pos : 0 < ρ) (ha_ne : a ≠ 0)
    (hx_norm : ∀ i, ‖x i‖ = ρ)
    (hx_sep : ∀ i j, i ≠ j → ‖x i - x j‖ = Real.sqrt 3 * ρ)
    (hlam_sq : ∀ i, lam i ^ 2 * (a - x i) = a)
    (hK_sum : K ≤ (3 / 4 : ℝ) * ‖∑ i, lam i‖ ^ 2)
    (hratio : ‖∑ i, lam i ^ 3‖ / ‖∑ i, lam i‖ = 1 + (2 / 7 : ℝ) * (1 - J / K)) :
    False := by
  have hK_pos : 0 < K := by linarith
  have hJK_nn : 0 ≤ J / K := div_nonneg hJ_nn hK_pos.le
  have hratio_le : ‖∑ i, lam i ^ 3‖ / ‖∑ i, lam i‖ ≤ 9 / 7 := by linarith
  have hsum_gt_8 : 8 < ‖∑ i, lam i‖ := by
    have hsq72 : (8 : ℝ) ^ 2 < ‖∑ i, lam i‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (∑ i, lam i)]
  obtain ⟨i₀, _, hi₀_max⟩ := exists_max_image univ (fun i => ‖lam i‖) univ_nonempty
  let r := ‖lam i₀‖
  have hr_gt : 8 / 3 < r := by
    have htri : ‖∑ i, lam i‖ ≤ ∑ i : Fin 3, ‖lam i‖ := norm_sum_le univ lam
    have hle3 : (∑ i : Fin 3, ‖lam i‖) ≤ 3 * r := by
      rw [Fin.sum_univ_three]
      linarith [hi₀_max 0 (mem_univ 0), hi₀_max 1 (mem_univ 1), hi₀_max 2 (mem_univ 2)]
    linarith
  have hr_gt_2 : 2 < r := by linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have h_eq_norm : ∀ i, ‖lam i‖ ^ 2 * ‖a - x i‖ = ‖a‖ := by
    intro i
    have h := congrArg norm (hlam_sq i)
    simpa [norm_mul, norm_pow] using h
  have h_dist_i₀ : ‖a - x i₀‖ < ‖a‖ / 4 := by
    have heq : r ^ 2 * ‖a - x i₀‖ = ‖a‖ := h_eq_norm i₀
    have h4 : 4 < r ^ 2 := by nlinarith
    have hpos_d : 0 < ‖a - x i₀‖ := by
      by_contra h0
      have hz : ‖a - x i₀‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, mul_zero] at heq
      linarith
    have hmul : 4 * ‖a - x i₀‖ < r ^ 2 * ‖a - x i₀‖ := mul_lt_mul_of_pos_right h4 hpos_d
    rw [heq] at hmul
    linarith
  have ha_lt : ‖a‖ < 4 * ρ / 3 := by
    have htri : ‖a‖ ≤ ‖a - x i₀‖ + ‖x i₀‖ := norm_le_norm_sub_add a (x i₀)
    rw [hx_norm i₀] at htri
    linarith
  have h_dist_i₀_ρ : ‖a - x i₀‖ < ρ / 3 := by linarith
  have hsqrt3_gt : 5 / 3 < Real.sqrt 3 := by
    have hsq : (5 / 3 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have h_other_lt_1 : ∀ j, j ≠ i₀ → ‖lam j‖ < 1 := by
    intro j hj
    have hsep := hx_sep i₀ j hj.symm
    have htri : ‖x i₀ - x j‖ ≤ ‖a - x i₀‖ + ‖a - x j‖ := by
      have heq_sub : x i₀ - x j = (a - x j) - (a - x i₀) := by ring
      rw [heq_sub]
      linarith [norm_sub_le (a - x j) (a - x i₀)]
    rw [hsep] at htri
    have hgt : 4 * ρ / 3 < ‖a - x j‖ := by nlinarith
    have hgt_a : ‖a‖ < ‖a - x j‖ := lt_trans ha_lt hgt
    have heq := h_eq_norm j
    have hsq_lt : ‖lam j‖ ^ 2 < 1 := by
      by_contra hge
      have h1 : 1 ≤ ‖lam j‖ ^ 2 := not_lt.mp hge
      have hm := mul_le_mul_of_nonneg_right h1 (norm_nonneg (a - x j))
      rw [one_mul, heq] at hm
      linarith
    nlinarith [norm_nonneg (lam j)]
  have hi₀_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
  have hsum_le_r_plus_2 : ‖∑ i, lam i‖ < r + 2 := by
    have htri : ‖∑ i, lam i‖ ≤ ∑ i : Fin 3, ‖lam i‖ := norm_sum_le univ lam
    have hsum3 : (∑ i : Fin 3, ‖lam i‖) = ‖lam 0‖ + ‖lam 1‖ + ‖lam 2‖ := Fin.sum_univ_three _
    rw [hsum3] at htri
    rcases hi₀_cases with h0 | h1 | h2
    · have hr_eq : r = ‖lam 0‖ := congrArg (fun k => ‖lam k‖) h0
      linarith [h_other_lt_1 1 (by rw [h0]; decide), h_other_lt_1 2 (by rw [h0]; decide)]
    · have hr_eq : r = ‖lam 1‖ := congrArg (fun k => ‖lam k‖) h1
      linarith [h_other_lt_1 0 (by rw [h1]; decide), h_other_lt_1 2 (by rw [h1]; decide)]
    · have hr_eq : r = ‖lam 2‖ := congrArg (fun k => ‖lam k‖) h2
      linarith [h_other_lt_1 0 (by rw [h2]; decide), h_other_lt_1 1 (by rw [h2]; decide)]
  have hr_gt_6 : 6 < r := by linarith
  have hcube_lower : r ^ 3 - 2 < ‖∑ i, lam i ^ 3‖ := by
    have hnorm_cube : ∀ j, ‖lam j ^ 3‖ = ‖lam j‖ ^ 3 := fun j => norm_pow (lam j) 3
    have hother_cube : ∀ j, j ≠ i₀ → ‖lam j ^ 3‖ < 1 := by
      intro j hj
      rw [hnorm_cube]
      have hlt := h_other_lt_1 j hj
      nlinarith [norm_nonneg (lam j), sq_nonneg ‖lam j‖]
    rcases hi₀_cases with h0 | h1 | h2
    · have hr_eq : r ^ 3 = ‖lam 0‖ ^ 3 := by dsimp [r]; rw [h0]
      have hsplit : lam 0 ^ 3 = (∑ i : Fin 3, lam i ^ 3) - (lam 1 ^ 3 + lam 2 ^ 3) := by
        rw [Fin.sum_univ_three]; ring
      have htri1 := norm_sub_le (∑ i : Fin 3, lam i ^ 3) (lam 1 ^ 3 + lam 2 ^ 3)
      rw [← hsplit, hnorm_cube 0] at htri1
      have htri2 := norm_add_le (lam 1 ^ 3) (lam 2 ^ 3)
      linarith [hother_cube 1 (by rw [h0]; decide), hother_cube 2 (by rw [h0]; decide)]
    · have hr_eq : r ^ 3 = ‖lam 1‖ ^ 3 := by dsimp [r]; rw [h1]
      have hsplit : lam 1 ^ 3 = (∑ i : Fin 3, lam i ^ 3) - (lam 0 ^ 3 + lam 2 ^ 3) := by
        rw [Fin.sum_univ_three]; ring
      have htri1 := norm_sub_le (∑ i : Fin 3, lam i ^ 3) (lam 0 ^ 3 + lam 2 ^ 3)
      rw [← hsplit, hnorm_cube 1] at htri1
      have htri2 := norm_add_le (lam 0 ^ 3) (lam 2 ^ 3)
      linarith [hother_cube 0 (by rw [h1]; decide), hother_cube 2 (by rw [h1]; decide)]
    · have hr_eq : r ^ 3 = ‖lam 2‖ ^ 3 := by dsimp [r]; rw [h2]
      have hsplit : lam 2 ^ 3 = (∑ i : Fin 3, lam i ^ 3) - (lam 0 ^ 3 + lam 1 ^ 3) := by
        rw [Fin.sum_univ_three]; ring
      have htri1 := norm_sub_le (∑ i : Fin 3, lam i ^ 3) (lam 0 ^ 3 + lam 1 ^ 3)
      rw [← hsplit, hnorm_cube 2] at htri1
      have htri2 := norm_add_le (lam 0 ^ 3) (lam 1 ^ 3)
      linarith [hother_cube 0 (by rw [h2]; decide), hother_cube 1 (by rw [h2]; decide)]
  have hsum_pos : 0 < ‖∑ i, lam i‖ := by linarith
  have hcube_gt_2 : 2 * ‖∑ i, lam i‖ < ‖∑ i, lam i ^ 3‖ := by
    have hr3 : 2 * (r + 2) < r ^ 3 - 2 := by nlinarith [sq_nonneg (r - 6)]
    linarith
  have hdiv_gt_2 : 2 < ‖∑ i, lam i ^ 3‖ / ‖∑ i, lam i‖ :=
    (lt_div_iff₀ hsum_pos).mpr hcube_gt_2
  linarith

private lemma primitive_cube_root_norm_and_sep {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    (∀ i : Fin 3, ‖ω ^ (i : ℕ)‖ = 1) ∧
    (∀ i j : Fin 3, i ≠ j → ‖ω ^ (i : ℕ) - ω ^ (j : ℕ)‖ = Real.sqrt 3 * 1) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hre : (ω ^ 2 + ω + 1).re = 0 := by rw [hω]; simp
  have him : (ω ^ 2 + ω + 1).im = 0 := by rw [hω]; simp
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re,
    Complex.add_im, Complex.mul_im, Complex.one_im] at hre him
  have him_ne : ω.im ≠ 0 := fun h0 => by
    rw [h0] at hre
    nlinarith [sq_nonneg (ω.re + 1 / 2)]
  have hre_val : ω.re = -1 / 2 := by
    have hfac : ω.im * (2 * ω.re + 1) = 0 := by linarith
    have h2 : 2 * ω.re + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left him_ne
    linarith
  have him_sq : ω.im ^ 2 = 3 / 4 := by
    rw [hre_val] at hre; nlinarith
  have hnorm_ω : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre_val]
      nlinarith
    nlinarith [norm_nonneg ω]
  have hnorm_pow : ∀ i : Fin 3, ‖ω ^ (i : ℕ)‖ = 1 := fun i => by
    rw [norm_pow, hnorm_ω, one_pow]
  have hnorm_sub1 : ‖ω - 1‖ = Real.sqrt 3 := by
    have hsq : ‖ω - 1‖ ^ 2 = 3 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre_val]
      nlinarith
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg (ω - 1), Real.sqrt_nonneg 3]
  refine ⟨hnorm_pow, fun i j hij => ?_⟩
  rw [mul_one]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · dsimp only; rw [pow_zero, pow_one, ← norm_neg, show -(1 - ω) = ω - 1 by ring, hnorm_sub1]
  · dsimp only
    have hrew : (1 : ℂ) - ω ^ 2 = ω ^ 2 * (ω - 1) := by linear_combination -(ω - 1) * hω
    rw [pow_zero, hrew, norm_mul, norm_pow, hnorm_ω, one_pow, one_mul, hnorm_sub1]
  · dsimp only; rw [pow_one, pow_zero, hnorm_sub1]
  · dsimp only
    rw [pow_one, show ω - ω ^ 2 = -ω * (ω - 1) by ring, norm_mul, norm_neg, hnorm_ω,
        one_mul, hnorm_sub1]
  · dsimp only
    have hrew : ω ^ 2 - 1 = -ω ^ 2 * (ω - 1) := by linear_combination (ω - 1) * hω
    rw [pow_zero, hrew, norm_mul, norm_neg, norm_pow, hnorm_ω, one_pow, one_mul, hnorm_sub1]
  · dsimp only
    rw [pow_one, show ω ^ 2 - ω = ω * (ω - 1) by ring, norm_mul, hnorm_ω, one_mul, hnorm_sub1]

/-- **Polymorphic `ℂ`-Algebra Cubic-Root (`q = 0`) Exclusion (`0 sorry`):** -/
theorem no_cubic_root_over_alg_C {κ : Type*} [Field κ] [Algebra ℂ κ]
    {U0 L0 : ℝ} (hU0_sq : 54 ≤ U0 ^ 2) (hUL_pos : 0 < U0 - L0 ^ 2)
    {ω u z_u : κ} {lam : Fin 3 → κ}
    (hω : ω ^ 2 + ω + 1 = 0)
    (hzu : z_u * u = 1)
    (hlam : ∀ i : Fin 3, (lam i) ^ 2 * (u - ω ^ (i : ℕ)) = u)
    (hK : (3 : κ) * (4 : κ)⁻¹ * (∑ i : Fin 3, lam i) ^ 2 = algebraMap ℂ κ ((U0 ^ 2 : ℝ) : ℂ))
    (hrat : (∑ i : Fin 3, (lam i) ^ 3) =
      algebraMap ℂ κ (((1 + (2 / 7 : ℝ) * (1 - L0 ^ 2 / U0) : ℝ) : ℂ)) * (∑ i : Fin 3, lam i)) :
    False := by
  let cK : ℂ := ((U0 ^ 2 : ℝ) : ℂ)
  let cR : ℂ := ((1 + (2 / 7 : ℝ) * (1 - L0 ^ 2 / U0) : ℝ) : ℂ)
  let X0 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 2
  let L0p : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 3
  let L1p : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 4
  let L2p : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 5
  let p_ω : MvPolynomial (Fin 6) ℂ := X0 ^ 2 + X0 + 1
  let p_u : MvPolynomial (Fin 6) ℂ := X2 * X1 - 1
  let p_l0 : MvPolynomial (Fin 6) ℂ := L0p ^ 2 * (X1 - 1) - X1
  let p_l1 : MvPolynomial (Fin 6) ℂ := L1p ^ 2 * (X1 - X0) - X1
  let p_l2 : MvPolynomial (Fin 6) ℂ := L2p ^ 2 * (X1 - X0 ^ 2) - X1
  let p_K : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.C (3 / 4 : ℂ) * (L0p + L1p + L2p) ^ 2 - MvPolynomial.C cK
  let p_R : MvPolynomial (Fin 6) ℂ :=
    (L0p ^ 3 + L1p ^ 3 + L2p ^ 3) - MvPolynomial.C cR * (L0p + L1p + L2p)
  let S : Set (MvPolynomial (Fin 6) ℂ) := {p_ω, p_u, p_l0, p_l1, p_l2, p_K, p_R}
  let v : Fin 6 → κ := ![ω, u, z_u, lam 0, lam 1, lam 2]
  have hsum_lam : lam 0 + lam 1 + lam 2 = ∑ i : Fin 3, lam i := (Fin.sum_univ_three lam).symm
  have hsum_lam3 : (lam 0) ^ 3 + (lam 1) ^ 3 + (lam 2) ^ 3 = ∑ i : Fin 3, (lam i) ^ 3 :=
    (Fin.sum_univ_three fun i => (lam i) ^ 3).symm
  have h34_map : algebraMap ℂ κ (3 / 4 : ℂ) = (3 : κ) * (4 : κ)⁻¹ := by
    rw [map_div₀, map_ofNat, map_ofNat, div_eq_mul_inv]
  have hv : ∀ p ∈ S, MvPolynomial.aeval v p = 0 := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [p_ω, X0, map_add, map_pow, map_one, MvPolynomial.aeval_X]
      exact hω
    · simp only [p_u, X1, X2, map_sub, map_mul, map_one, MvPolynomial.aeval_X]
      exact sub_eq_zero.mpr hzu
    · simp only [p_l0, L0p, X1, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X]
      have h0 := hlam 0; dsimp at h0; rw [pow_zero] at h0
      exact sub_eq_zero.mpr h0
    · simp only [p_l1, L1p, X1, X0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
      have h1 := hlam 1; dsimp at h1; rw [pow_one] at h1
      exact sub_eq_zero.mpr h1
    · simp only [p_l2, L2p, X1, X0, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
      have h2 := hlam 2; dsimp at h2
      exact sub_eq_zero.mpr h2
    · simp only [p_K, L0p, L1p, L2p, map_sub, map_mul, map_pow, map_add,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change algebraMap ℂ κ (3 / 4 : ℂ) * (lam 0 + lam 1 + lam 2) ^ 2 - algebraMap ℂ κ cK = 0
      rw [h34_map, hsum_lam, hK]; dsimp only [cK]; ring
    · simp only [p_R, L0p, L1p, L2p, map_sub, map_mul, map_pow, map_add,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change (lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3) - algebraMap ℂ κ cR * (lam 0 + lam 1 + lam 2) = 0
      rw [hsum_lam3, hsum_lam, hrat]; dsimp only [cR]; ring
  obtain ⟨x, hx⟩ := exists_complex_zero_of_aeval_zero S v hv
  have hx_ω : (x 0) ^ 2 + x 0 + 1 = 0 := by
    simpa [p_ω, X0] using hx p_ω (by simp [S])
  have hx_u : x 2 * x 1 = 1 := by
    have h := hx p_u (by simp [S])
    simpa [p_u, X1, X2, sub_eq_zero] using h
  let lamC : Fin 3 → ℂ := ![x 3, x 4, x 5]
  have hlamC : ∀ i : Fin 3, (lamC i) ^ 2 * (x 1 - (x 0) ^ (i : ℕ)) = x 1 := by
    intro i
    fin_cases i
    · have h := hx p_l0 (by simp [S])
      dsimp [lamC]; rw [pow_zero]
      simpa [p_l0, L0p, X1, sub_eq_zero] using h
    · have h := hx p_l1 (by simp [S])
      dsimp [lamC]; rw [pow_one]
      simpa [p_l1, L1p, X1, X0, sub_eq_zero] using h
    · have h := hx p_l2 (by simp [S])
      dsimp [lamC]
      simpa [p_l2, L2p, X1, X0, sub_eq_zero] using h
  have hKC : (U0 ^ 2 : ℂ) = (3 / 4 : ℂ) * (∑ i : Fin 3, lamC i) ^ 2 := by
    have h := hx p_K (by simp [S])
    rw [Fin.sum_univ_three]
    dsimp [lamC]
    have h' : (3 / 4 : ℂ) * (x 3 + x 4 + x 5) ^ 2 - cK = 0 := by
      simpa [p_K, L0p, L1p, L2p] using h
    dsimp only [cK] at h'
    push_cast at h'
    exact (sub_eq_zero.mp h').symm
  have hRC : (∑ i : Fin 3, (lamC i) ^ 3) = cR * (∑ i : Fin 3, lamC i) := by
    have h := hx p_R (by simp [S])
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [lamC]
    have h' : ((x 3) ^ 3 + (x 4) ^ 3 + (x 5) ^ 3) - cR * (x 3 + x 4 + x 5) = 0 := by
      simpa [p_R, L0p, L1p, L2p] using h
    exact sub_eq_zero.mp h'
  have hU0_pos : 0 < U0 := by nlinarith [sq_nonneg L0]
  let K : ℝ := U0 ^ 2
  let J : ℝ := L0 ^ 2 * U0
  have hJ_nn : 0 ≤ J := mul_nonneg (sq_nonneg L0) hU0_pos.le
  have hJK_lt : J < K := by
    dsimp [J, K]; nlinarith
  have hJK_div : J / K = L0 ^ 2 / U0 := by
    dsimp [J, K]
    rw [sq U0, mul_div_mul_right _ _ hU0_pos.ne']
  have ha_ne : x 1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hx_u; exact zero_ne_one hx_u
  obtain ⟨hx_norm, hx_sep⟩ := primitive_cube_root_norm_and_sep hx_ω
  have hsumC_ne : (∑ i : Fin 3, lamC i) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num), mul_zero] at hKC
    have hK0 : (U0 ^ 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by simpa using hKC)
    linarith
  have hK_sum : K ≤ (3 / 4 : ℝ) * ‖∑ i : Fin 3, lamC i‖ ^ 2 := by
    have hnorm := congrArg norm hKC
    have hnorm_K : ‖(U0 ^ 2 : ℂ)‖ = K := by
      dsimp [K]
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hnorm_K, norm_mul, hnorm_34, norm_pow] at hnorm
    linarith
  have hratio_norm :
      ‖∑ i : Fin 3, (lamC i) ^ 3‖ / ‖∑ i : Fin 3, lamC i‖ = 1 + (2 / 7 : ℝ) * (1 - J / K) := by
    have hdiv : (∑ i : Fin 3, (lamC i) ^ 3) / (∑ i : Fin 3, lamC i) = cR := by
      rw [hRC, mul_div_cancel_right₀ _ hsumC_ne]
    have hnorm := congrArg norm hdiv
    have hrhs_nn : 0 ≤ 1 + (2 / 7 : ℝ) * (1 - L0 ^ 2 / U0) := by
      have hle1 : L0 ^ 2 / U0 ≤ 1 := (div_le_one hU0_pos).mpr (by linarith)
      linarith
    dsimp [cR] at hnorm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrhs_nn, ← hJK_div] at hnorm
    exact hnorm
  exact finite_triangle_cubic_root_exclusion hJ_nn hU0_sq zero_lt_one ha_ne hx_norm hx_sep
    hlamC hK_sum hratio_norm

/-! ## 2. Shifted Laurent Cauchy-Product Helper & `IsNontrueTriangle` Leading Resonance -/

lemma coeff_mul_of_orderTop_ge {κ : Type*} [Field κ]
    {f g : LaurentSeries κ} {a b : ℤ}
    (hf : ((a : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hg : ((b : ℤ) : WithTop ℤ) ≤ g.orderTop) (d : ℕ) :
    (f * g).coeff (a + b + (d : ℤ)) =
      ∑ m ∈ Finset.range (d + 1),
        f.coeff (a + (m : ℤ)) * g.coeff (b + ((d - m : ℕ) : ℤ)) := by
  let f0 : LaurentSeries κ := HahnSeries.single (-a) 1 * f
  let g0 : LaurentSeries κ := HahnSeries.single (-b) 1 * g
  have hsingle_ge : ∀ m : ℤ, ((m : ℤ) : WithTop ℤ) ≤ (HahnSeries.single m (1 : κ)).orderTop := by
    intro m
    rw [le_orderTop_iff_coeff_eq_zero]
    intro k hk
    exact HahnSeries.coeff_single_of_ne (by omega)
  have hf0_nn : ((0 : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
    dsimp only [f0]
    simpa using orderTop_mul_ge (hsingle_ge (-a)) hf
  have hg0_nn : ((0 : ℤ) : WithTop ℤ) ≤ g0.orderTop := by
    dsimp only [g0]
    simpa using orderTop_mul_ge (hsingle_ge (-b)) hg
  obtain ⟨Pf, hPf⟩ := (zero_le_orderTop_iff_exists_powerSeries f0).mp hf0_nn
  obtain ⟨Pg, hPg⟩ := (zero_le_orderTop_iff_exists_powerSeries g0).mp hg0_nn
  have hfg_eq : f0 * g0 = HahnSeries.single (-(a + b)) 1 * (f * g) := by
    dsimp [f0, g0]
    have hmul_s : (HahnSeries.single (-a) (1 : κ)) * HahnSeries.single (-b) 1 =
        HahnSeries.single (-(a + b)) 1 := by
      rw [HahnSeries.single_mul_single, mul_one, show (-a + -b : ℤ) = -(a + b) by omega]
    calc (HahnSeries.single (-a) 1 * f) * (HahnSeries.single (-b) 1 * g)
        = (HahnSeries.single (-a) 1 * HahnSeries.single (-b) 1) * (f * g) := by ring
      _ = HahnSeries.single (-(a + b)) 1 * (f * g) := by rw [hmul_s]
  have lhs_eq : (f0 * g0).coeff (d : ℤ) = (f * g).coeff (a + b + (d : ℤ)) := by
    rw [hfg_eq, HahnSeries.coeff_single_mul,
        show ((d : ℤ) - -(a + b) : ℤ) = a + b + (d : ℤ) by omega, one_mul]
  rw [← lhs_eq, hPf, hPg, ← map_mul, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcf : (PowerSeries.coeff m Pf) = f.coeff (a + (m : ℤ)) := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (m : ℤ)) hPf
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hc
    dsimp [f0] at hc
    rw [HahnSeries.coeff_single_mul, show ((m : ℤ) - -a : ℤ) = a + (m : ℤ) by omega,
        one_mul] at hc
    exact hc.symm
  have hcg : (PowerSeries.coeff (d - m) Pg) = g.coeff (b + ((d - m : ℕ) : ℤ)) := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((d - m : ℕ) : ℤ)) hPg
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hc
    dsimp [g0] at hc
    rw [HahnSeries.coeff_single_mul,
        show (((d - m : ℕ) : ℤ) - -b : ℤ) = b + ((d - m : ℕ) : ℤ) by omega, one_mul] at hc
    exact hc.symm
  rw [hcf, hcg]

namespace FiniteInertialLaurentModel

section NontrueTriangleProfile

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Branch B (`m_t = 2`, `k = 1` Normalized Order-`1/2` Nontrue Triangle on `{0, 1, 2}` with
exterior body `3`) from `three_or_more_zeros_classification`. -/
structure IsNontrueTriangle (M : FiniteInertialLaurentModel κ) : Prop where
  hnorm : M.IsNormalizedTime
  hm_t : M.m_t = 2
  hd0 : (M.d 0).order = 1
  hd1 : (M.d 1).order = 1
  hd3 : (M.d 3).order = 1
  hd2 : (M.d 2).order = 0
  hd4 : (M.d 4).order = 0
  hd5 : (M.d 5).order = 0
  hqP0_ne : (M.qP 1 - M.qP 0).coeff 0 ≠ 0
  hqP1_ne : (M.qP 2 - M.qP 0).coeff 0 ≠ 0
  hqP3_ne : (M.qP 2 - M.qP 1).coeff 0 ≠ 0
  hqM0_ord : (M.qM 1 - M.qM 0).order = 2
  hqM1_ord : (M.qM 2 - M.qM 0).order = 2
  hqM3_ord : (M.qM 2 - M.qM 1).order = 2

/-- Cyclic edge `12, 23, 31` (`0 → 1, 1 → 2, 2 → 0`) leading observables at a nontrue triangle. -/
noncomputable def ntX1 (M : FiniteInertialLaurentModel κ) : κ := (M.qP 1 - M.qP 0).coeff 0
noncomputable def ntX2 (M : FiniteInertialLaurentModel κ) : κ := (M.qP 2 - M.qP 1).coeff 0
noncomputable def ntX3 (M : FiniteInertialLaurentModel κ) : κ := (M.qP 0 - M.qP 2).coeff 0

noncomputable def ntY1 (M : FiniteInertialLaurentModel κ) : κ := (M.qM 1 - M.qM 0).coeff 2
noncomputable def ntY2 (M : FiniteInertialLaurentModel κ) : κ := (M.qM 2 - M.qM 1).coeff 2
noncomputable def ntY3 (M : FiniteInertialLaurentModel κ) : κ := (M.qM 0 - M.qM 2).coeff 2

noncomputable def ntZ1 (M : FiniteInertialLaurentModel κ) : κ := (M.r 0).coeff (-1)
noncomputable def ntZ2 (M : FiniteInertialLaurentModel κ) : κ := (M.r 3).coeff (-1)
noncomputable def ntZ3 (M : FiniteInertialLaurentModel κ) : κ := (M.r 1).coeff (-1)

/-- Even cyclic shift `0 ↦ 1 ↦ 2 ↦ 0` fixing body `3`. -/
def permCyc012 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

/-- Even cyclic shift `0 ↦ 2 ↦ 1 ↦ 0` fixing body `3`. -/
def permCyc021 : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

lemma IsNontrueTriangle.perm_cyc012 {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) : (M.perm permCyc012).IsNontrueTriangle where
  hnorm := hM.hnorm.perm permCyc012
  hm_t := hM.hm_t
  hd0 := hM.hd3
  hd1 := hM.hd0
  hd3 := hM.hd1
  hd2 := hM.hd4
  hd4 := hM.hd5
  hd5 := hM.hd2
  hqP0_ne := hM.hqP3_ne
  hqP1_ne := by
    change (M.qP 0 - M.qP 1).coeff 0 ≠ 0
    rw [show M.qP 0 - M.qP 1 = -(M.qP 1 - M.qP 0) by ring, HahnSeries.coeff_neg, neg_ne_zero]
    exact hM.hqP0_ne
  hqP3_ne := by
    change (M.qP 0 - M.qP 2).coeff 0 ≠ 0
    rw [show M.qP 0 - M.qP 2 = -(M.qP 2 - M.qP 0) by ring, HahnSeries.coeff_neg, neg_ne_zero]
    exact hM.hqP1_ne
  hqM0_ord := hM.hqM3_ord
  hqM1_ord := by
    change (M.qM 0 - M.qM 1).order = 2
    rw [show M.qM 0 - M.qM 1 = -(M.qM 1 - M.qM 0) by ring, HahnSeries.order_neg]
    exact hM.hqM0_ord
  hqM3_ord := by
    change (M.qM 0 - M.qM 2).order = 2
    rw [show M.qM 0 - M.qM 2 = -(M.qM 2 - M.qM 0) by ring, HahnSeries.order_neg]
    exact hM.hqM1_ord

lemma ntZ_perm_cyc012 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc012).ntZ1 = M.ntZ2 ∧
    (M.perm permCyc012).ntZ2 = M.ntZ3 ∧
    (M.perm permCyc012).ntZ3 = M.ntZ1 := ⟨rfl, rfl, rfl⟩

lemma ntX_perm_cyc012 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc012).ntX1 = M.ntX2 ∧
    (M.perm permCyc012).ntX2 = M.ntX3 ∧
    (M.perm permCyc012).ntX3 = M.ntX1 := by
  refine ⟨rfl, rfl, ?_⟩
  change (M.qP 1 - M.qP 0).coeff 0 = (M.qP 1 - M.qP 0).coeff 0
  rfl

lemma ntY_perm_cyc012 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc012).ntY1 = M.ntY2 ∧
    (M.perm permCyc012).ntY2 = M.ntY3 ∧
    (M.perm permCyc012).ntY3 = M.ntY1 := ⟨rfl, rfl, rfl⟩

lemma IsNontrueTriangle.perm_cyc021 {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) : (M.perm permCyc021).IsNontrueTriangle where
  hnorm := hM.hnorm.perm permCyc021
  hm_t := hM.hm_t
  hd0 := hM.hd1
  hd1 := hM.hd3
  hd3 := hM.hd0
  hd2 := hM.hd5
  hd4 := hM.hd2
  hd5 := hM.hd4
  hqP0_ne := by
    change (M.qP 0 - M.qP 2).coeff 0 ≠ 0
    rw [show M.qP 0 - M.qP 2 = -(M.qP 2 - M.qP 0) by ring, HahnSeries.coeff_neg, neg_ne_zero]
    exact hM.hqP1_ne
  hqP1_ne := by
    change (M.qP 1 - M.qP 2).coeff 0 ≠ 0
    rw [show M.qP 1 - M.qP 2 = -(M.qP 2 - M.qP 1) by ring, HahnSeries.coeff_neg, neg_ne_zero]
    exact hM.hqP3_ne
  hqP3_ne := hM.hqP0_ne
  hqM0_ord := by
    change (M.qM 0 - M.qM 2).order = 2
    rw [show M.qM 0 - M.qM 2 = -(M.qM 2 - M.qM 0) by ring, HahnSeries.order_neg]
    exact hM.hqM1_ord
  hqM1_ord := by
    change (M.qM 1 - M.qM 2).order = 2
    rw [show M.qM 1 - M.qM 2 = -(M.qM 2 - M.qM 1) by ring, HahnSeries.order_neg]
    exact hM.hqM3_ord
  hqM3_ord := hM.hqM0_ord

lemma ntZ_perm_cyc021 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc021).ntZ1 = M.ntZ3 ∧
    (M.perm permCyc021).ntZ2 = M.ntZ1 ∧
    (M.perm permCyc021).ntZ3 = M.ntZ2 := ⟨rfl, rfl, rfl⟩

lemma ntX_perm_cyc021 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc021).ntX1 = M.ntX3 ∧
    (M.perm permCyc021).ntX2 = M.ntX1 ∧
    (M.perm permCyc021).ntX3 = M.ntX2 := ⟨rfl, rfl, rfl⟩

lemma ntY_perm_cyc021 (M : FiniteInertialLaurentModel κ) :
    (M.perm permCyc021).ntY1 = M.ntY3 ∧
    (M.perm permCyc021).ntY2 = M.ntY1 ∧
    (M.perm permCyc021).ntY3 = M.ntY2 := ⟨rfl, rfl, rfl⟩

/-- Leading sums and reciprocal-square relations at an order-`1/2` nontrue triangle (`0 sorry`). -/
lemma IsNontrueTriangle.leading_relations {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) :
    M.ntX1 + M.ntX2 + M.ntX3 = 0 ∧
    M.ntY1 + M.ntY2 + M.ntY3 = 0 ∧
    M.ntZ1 + M.ntZ2 + M.ntZ3 = 0 ∧
    M.ntX1 * M.ntY1 * M.ntZ1 ^ 2 = 1 ∧
    M.ntX2 * M.ntY2 * M.ntZ2 ^ 2 = 1 ∧
    M.ntX3 * M.ntY3 * M.ntZ3 ^ 2 = 1 ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ (M.r 3).orderTop ∧
    ((-1 : ℤ) : WithTop ℤ) ≤ (M.r 1).orderTop ∧
    ((0 : ℤ) : WithTop ℤ) ≤ (M.r 2).orderTop ∧
    ((0 : ℤ) : WithTop ℤ) ≤ (M.r 4).orderTop ∧
    ((0 : ℤ) : WithTop ℤ) ≤ (M.r 5).orderTop ∧
    ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 1 - M.qM 0).orderTop ∧
    ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 2 - M.qM 1).orderTop ∧
    ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 0 - M.qM 2).orderTop := by
  have hx_sum : M.ntX1 + M.ntX2 + M.ntX3 = 0 := by
    dsimp only [ntX1, ntX2, ntX3]
    rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add,
        show (M.qP 1 - M.qP 0) + (M.qP 2 - M.qP 1) + (M.qP 0 - M.qP 2) = 0 by ring,
        HahnSeries.coeff_zero]
  have hy_sum : M.ntY1 + M.ntY2 + M.ntY3 = 0 := by
    dsimp only [ntY1, ntY2, ntY3]
    rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add,
        show (M.qM 1 - M.qM 0) + (M.qM 2 - M.qM 1) + (M.qM 0 - M.qM 2) = 0 by ring,
        HahnSeries.coeff_zero]
  have hr_ge : ∀ (e : Fin 6) (s : ℤ), (M.d e).order = s →
      ((-s : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := fun e s hs => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1, hs]
  have hr0_ge := hr_ge 0 1 hM.hd0
  have hr1_ge := hr_ge 1 1 hM.hd1
  have hr3_ge := hr_ge 3 1 hM.hd3
  have hr2_ge := by simpa using hr_ge 2 0 hM.hd2
  have hr4_ge := by simpa using hr_ge 4 0 hM.hd4
  have hr5_ge := by simpa using hr_ge 5 0 hM.hd5
  have hz_sum : M.ntZ1 + M.ntZ2 + M.ntZ3 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-1)) M.hr_sum
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne (by omega : (-1 : ℤ) ≠ 0)] at hc
    have h2 : (M.r 2).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hr2_ge)
    have h4 : (M.r 4).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hr4_ge)
    have h5 : (M.r 5).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hr5_ge)
    rw [h2, h4, h5] at hc
    dsimp [ntZ1, ntZ2, ntZ3]
    linear_combination hc
  have hqM_ne : ∀ (i j : Fin 4), (M.qM j - M.qM i).order = 2 → M.qM j - M.qM i ≠ 0 :=
    fun i j hord h0 => by rw [h0, HahnSeries.order_zero] at hord; omega
  have hqM0_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 1 - M.qM 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hqM_ne 0 1 hM.hqM0_ord), hM.hqM0_ord]
  have hqM3_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 2 - M.qM 1).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hqM_ne 1 2 hM.hqM3_ord), hM.hqM3_ord]
  have hqM1_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.qM 0 - M.qM 2).orderTop := by
    rw [show M.qM 0 - M.qM 2 = -(M.qM 2 - M.qM 0) by ring, orderTop_neg_eq,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (hqM_ne 0 2 hM.hqM1_ord), hM.hqM1_ord]
  have hxyz : ∀ (e : Fin 6) (i j : Fin 4),
      M.ZL e = (M.qP j - M.qP i) * (M.qM j - M.qM i) →
      ((2 : ℤ) : WithTop ℤ) ≤ (M.qM j - M.qM i).orderTop →
      ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      (M.qP j - M.qP i).coeff 0 * (M.qM j - M.qM i).coeff 2 * ((M.r e).coeff (-1)) ^ 2 = 1 := by
    intro e i j hZ hM_ge hr_e
    have hP_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.qP j - M.qP i).orderTop :=
      orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i)
    have hZ_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [hZ, show (2 : ℤ) = 0 + 2 by omega]
      exact orderTop_mul_ge hP_ge hM_ge
    have hr2_ge : ((-2 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 : ℤ) = -1 + -1 by omega]
      exact orderTop_mul_ge hr_e hr_e
    have h1 := congrArg (fun f : LaurentSeries κ => f.coeff 0) (M.hZr_inv e)
    change (M.ZL e * (M.r e) ^ 2).coeff (2 + -2 + (0 : ℕ)) = (1 : LaurentSeries κ).coeff 0 at h1
    rw [coeff_mul_of_orderTop_ge hZ_ge hr2_ge 0, Finset.sum_range_one] at h1
    have h1_rhs : (1 : LaurentSeries κ).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
    have hZ_c2 : (M.ZL e).coeff 2 = (M.qP j - M.qP i).coeff 0 * (M.qM j - M.qM i).coeff 2 := by
      rw [hZ, show (2 : ℤ) = 0 + 2 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hP_ge hM_ge 0, Finset.sum_range_one]
      simp
    have hr2_c : ((M.r e) ^ 2).coeff (-2) = ((M.r e).coeff (-1)) ^ 2 := by
      rw [sq, show (-2 : ℤ) = -1 + -1 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hr_e hr_e 0, Finset.sum_range_one]
      simp [sq]
    simp only [Nat.cast_zero, add_zero, tsub_zero] at h1
    rw [hZ_c2, hr2_c, h1_rhs] at h1
    exact h1
  refine ⟨hx_sum, hy_sum, hz_sum,
    hxyz 0 0 1 (M.ZL_eq_qP_sub_mul_qM_sub 0) hqM0_ge hr0_ge,
    hxyz 3 1 2 (M.ZL_eq_qP_sub_mul_qM_sub 3) hqM3_ge hr3_ge,
    hxyz 1 2 0 (by rw [M.ZL_eq_qP_sub_mul_qM_sub 1]; dsimp [sqDistPair, Matrix.cons_val]; ring) hqM1_ge hr1_ge,
    hr0_ge, hr3_ge, hr1_ge, hr2_ge, hr4_ge, hr5_ge, hqM0_ge, hqM3_ge, hqM1_ge⟩

lemma IsNontrueTriangle.leading_nonzero {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) :
    M.ntX1 ≠ 0 ∧ M.ntX2 ≠ 0 ∧ M.ntX3 ≠ 0 ∧
    M.ntY1 ≠ 0 ∧ M.ntY2 ≠ 0 ∧ M.ntY3 ≠ 0 ∧
    M.ntZ1 ≠ 0 ∧ M.ntZ2 ≠ 0 ∧ M.ntZ3 ≠ 0 := by
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := hM.leading_relations
  have hnz : ∀ {x y z : κ}, x * y * z ^ 2 = 1 → x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := fun {x y z} h =>
    ⟨fun hx => by rw [hx, zero_mul, zero_mul] at h; exact zero_ne_one h,
     fun hy => by rw [hy, mul_zero, zero_mul] at h; exact zero_ne_one h,
     fun hz => by rw [hz, zero_pow (by norm_num), mul_zero] at h; exact zero_ne_one h⟩
  exact ⟨(hnz h1).1, (hnz h2).1, (hnz h3).1,
         (hnz h1).2.1, (hnz h2).2.1, (hnz h3).2.1,
         (hnz h1).2.2, (hnz h2).2.2, (hnz h3).2.2⟩

/-- First `z¹` / `z³` coefficients of cyclic edge differences and `[z⁻²]` resonance (`0 sorry`). -/
lemma IsNontrueTriangle.first_edge_coeffs_and_resonance {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) :
    let k1 := M.ntZ1 ^ 3
    let k2 := M.ntZ2 ^ 3
    let k3 := M.ntZ3 ^ 3
    let Dx1 := -2 * k1 * M.ntX1 + k2 * M.ntX2 + k3 * M.ntX3
    let Dx2 := -2 * k2 * M.ntX2 + k3 * M.ntX3 + k1 * M.ntX1
    let Dx3 := -2 * k3 * M.ntX3 + k1 * M.ntX1 + k2 * M.ntX2
    let Dy1 := -2 * k1 * M.ntY1 + k2 * M.ntY2 + k3 * M.ntY3
    let Dy2 := -2 * k2 * M.ntY2 + k3 * M.ntY3 + k1 * M.ntY1
    let Dy3 := -2 * k3 * M.ntY3 + k1 * M.ntY1 + k2 * M.ntY2
    let W := M.ntY1 * M.ntX2 - M.ntX1 * M.ntY2
    (M.qP 1 - M.qP 0).coeff 1 = -4 * Dx1 ∧
    (M.qP 2 - M.qP 1).coeff 1 = -4 * Dx2 ∧
    (M.qP 0 - M.qP 2).coeff 1 = -4 * Dx3 ∧
    (M.qM 1 - M.qM 0).coeff 3 = (4 : κ) * (3 : κ)⁻¹ * Dy1 ∧
    (M.qM 2 - M.qM 1).coeff 3 = (4 : κ) * (3 : κ)⁻¹ * Dy2 ∧
    (M.qM 0 - M.qM 2).coeff 3 = (4 : κ) * (3 : κ)⁻¹ * Dy3 ∧
    2 * W * k1 * (k2 - k3) * (M.ntY1)⁻¹ = 2 * W * k2 * (k3 - k1) * (M.ntY2)⁻¹ ∧
    2 * W * k2 * (k3 - k1) * (M.ntY2)⁻¹ = 2 * W * k3 * (k1 - k2) * (M.ntY3)⁻¹ := by
  dsimp only
  obtain ⟨hx_sum, hy_sum, hz_sum, hxyz1, hxyz2, hxyz3,
    hr0_ge, hr3_ge, hr1_ge, hr2_ge, hr4_ge, hr5_ge,
    hqM0_ge, hqM3_ge, hqM1_ge⟩ := hM.leading_relations
  obtain ⟨hx1_ne, hx2_ne, hx3_ne, hy1_ne, hy2_ne, hy3_ne, hz1_ne, hz2_ne, hz3_ne⟩ :=
    hM.leading_nonzero
  -- Expand Newton equations for bodies `0, 1, 2`:
  have hNP : ∀ i : Fin 4, M.Dt (M.Dt (M.qP i)) =
      ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qP j - M.qP i) := M.hNewton_plus
  have hNM : ∀ i : Fin 4, M.Dt (M.Dt (M.qM i)) =
      ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qM j - M.qM i) := M.hNewton_minus
  have hNP0 : M.Dt (M.Dt (M.qP 0)) =
      (M.r 0) ^ 3 * (M.qP 1 - M.qP 0) - (M.r 1) ^ 3 * (M.qP 0 - M.qP 2) +
        (M.r 2) ^ 3 * (M.qP 3 - M.qP 0) := by
    have h := hNP 0
    have hs : (Finset.univ.erase (0 : Fin 4)) = ({1, 2, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  have hNP1 : M.Dt (M.Dt (M.qP 1)) =
      -(M.r 0) ^ 3 * (M.qP 1 - M.qP 0) + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
        (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) := by
    have h := hNP 1
    have hs : (Finset.univ.erase (1 : Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  have hNP2 : M.Dt (M.Dt (M.qP 2)) =
      -(M.r 3) ^ 3 * (M.qP 2 - M.qP 1) + (M.r 1) ^ 3 * (M.qP 0 - M.qP 2) +
        (M.r 5) ^ 3 * (M.qP 3 - M.qP 2) := by
    have h := hNP 2
    have hs : (Finset.univ.erase (2 : Fin 4)) = ({0, 1, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  have hNM0 : M.Dt (M.Dt (M.qM 0)) =
      (M.r 0) ^ 3 * (M.qM 1 - M.qM 0) - (M.r 1) ^ 3 * (M.qM 0 - M.qM 2) +
        (M.r 2) ^ 3 * (M.qM 3 - M.qM 0) := by
    have h := hNM 0
    have hs : (Finset.univ.erase (0 : Fin 4)) = ({1, 2, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  have hNM1 : M.Dt (M.Dt (M.qM 1)) =
      -(M.r 0) ^ 3 * (M.qM 1 - M.qM 0) + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
        (M.r 4) ^ 3 * (M.qM 3 - M.qM 1) := by
    have h := hNM 1
    have hs : (Finset.univ.erase (1 : Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  have hNM2 : M.Dt (M.Dt (M.qM 2)) =
      -(M.r 3) ^ 3 * (M.qM 2 - M.qM 1) + (M.r 1) ^ 3 * (M.qM 0 - M.qM 2) +
        (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) := by
    have h := hNM 2
    have hs : (Finset.univ.erase (2 : Fin 4)) = ({0, 1, 3} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp [edgeOfPair]; ring
  -- Order bounds for `(r e)^3`:
  have hr3_ge_of : ∀ (e : Fin 6) (a : ℤ), ((a : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      (((3 * a : ℤ)) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := fun e a ha => by
    rw [show (M.r e) ^ 3 = (M.r e) * ((M.r e) * (M.r e)) by ring,
        show (3 * a : ℤ) = a + (a + a) by omega]
    exact orderTop_mul_ge ha (orderTop_mul_ge ha ha)
  have hr0_3_ge := hr3_ge_of 0 (-1) hr0_ge
  have hr3_3_ge := hr3_ge_of 3 (-1) hr3_ge
  have hr1_3_ge := hr3_ge_of 1 (-1) hr1_ge
  have hr2_3_ge := by simpa using hr3_ge_of 2 0 hr2_ge
  have hr4_3_ge := by simpa using hr3_ge_of 4 0 hr4_ge
  have hr5_3_ge := by simpa using hr3_ge_of 5 0 hr5_ge
  have hext_van : ∀ {e : Fin 6} {q : Fin 4 → LaurentSeries κ},
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop →
      (∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      ∀ (i j : Fin 4) (n : ℤ), n < 0 → (((M.r e) ^ 3) * (q j - q i)).coeff n = 0 := by
    intro e q hr_nn hq_nn i j n hn
    have hge : ((0 : ℤ) : WithTop ℤ) ≤ (((M.r e) ^ 3) * (q j - q i)).orderTop := by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge hr_nn (orderTop_sub_ge (hq_nn j) (hq_nn i))
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn).trans_le hge)
  -- Leading `z^{-3}` coefficient of `(r e)^3` and first two coefficients of `(r e)^3 * Δ`:
  have hr3_c_neg3 : ∀ (e : Fin 6), ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      ((M.r e) ^ 3).coeff (-3) = ((M.r e).coeff (-1)) ^ 3 ∧
      ((M.r e) ^ 3).coeff (-2) = 3 * ((M.r e).coeff (-1)) ^ 2 * (M.r e).coeff 0 := by
    intro e hre
    have hr2_e : ((-2 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 : ℤ) = -1 + -1 by omega]; exact orderTop_mul_ge hre hre
    have hr2_c0 : ((M.r e) ^ 2).coeff (-2) = ((M.r e).coeff (-1)) ^ 2 := by
      rw [sq, show (-2 : ℤ) = -1 + -1 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hre hre 0, Finset.sum_range_one]
      simp [sq]
    have hr2_c1 : ((M.r e) ^ 2).coeff (-1) = 2 * (M.r e).coeff (-1) * (M.r e).coeff 0 := by
      rw [sq, show (-1 : ℤ) = -1 + -1 + (1 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hre hre 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp; ring
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 : ℤ) = -2 + -1 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hr2_e hre 0, Finset.sum_range_one]
      simp [hr2_c0]; ring
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-2 : ℤ) = -2 + -1 + (1 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hr2_e hre 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hr2_c0, hr2_c1]; ring
  -- Evaluate `(qP j - qP i).coeff 1` from `[z^{-3}]` of `Dt^2 (qP j - qP i)`:
  have hDt2_c : ∀ (f : LaurentSeries κ) (n : ℤ),
      (M.Dt (M.Dt f)).coeff n =
        ((4 : κ)⁻¹ * ((n + 4 : ℤ) : κ) * ((n + 2 : ℤ) : κ)) * f.coeff (n + 4) := fun f n => by
    rw [hM.hnorm.coeff_Dt_sq f n, hM.hm_t]; norm_num
  have hintP_c_neg3 : ∀ (e : Fin 6) (i j : Fin 4),
      (((-3 : ℤ)) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop →
      ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      (((M.r e) ^ 3) * (M.qP j - M.qP i)).coeff (-3) =
        ((M.r e).coeff (-1)) ^ 3 * (M.qP j - M.qP i).coeff 0 := by
    intro e i j hr3_e hre
    have hP_ge := orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i)
    rw [show (-3 : ℤ) = -3 + 0 + (0 : ℕ) by omega,
        coeff_mul_of_orderTop_ge hr3_e hP_ge 0, Finset.sum_range_one]
    simp [(hr3_c_neg3 e hre).1]
  have hx1_c1 : (M.qP 1 - M.qP 0).coeff 1 =
      -4 * (-2 * M.ntZ1 ^ 3 * M.ntX1 + M.ntZ2 ^ 3 * M.ntX2 + M.ntZ3 ^ 3 * M.ntX3) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-3))
      (show M.Dt (M.Dt (M.qP 1 - M.qP 0)) = M.Dt (M.Dt (M.qP 1)) - M.Dt (M.Dt (M.qP 0)) from
        M.Dt_sub _ _ ▸ congrArg M.Dt (M.Dt_sub _ _))
    rw [hDt2_c _ (-3), show (-3 + 4 : ℤ) = 1 by omega, show (-3 + 2 : ℤ) = -1 by omega,
        hNP1, hNP0] at hc
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_neg_mul,
      hintP_c_neg3 0 0 1 hr0_3_ge hr0_ge, hintP_c_neg3 3 1 2 hr3_3_ge hr3_ge,
      hintP_c_neg3 1 2 0 hr1_3_ge hr1_ge,
      hext_van hr4_3_ge M.qP_orderTop_nonneg 1 3 (-3) (by omega),
      hext_van hr2_3_ge M.qP_orderTop_nonneg 0 3 (-3) (by omega),
      Int.cast_neg, Int.cast_one] at hc
    dsimp only [ntX1, ntX2, ntX3, ntZ1, ntZ2, ntZ3] at hc ⊢
    simp only [HahnSeries.coeff_sub]
    linear_combination -4 * hc
  have hx2_c1 : (M.qP 2 - M.qP 1).coeff 1 =
      -4 * (-2 * M.ntZ2 ^ 3 * M.ntX2 + M.ntZ3 ^ 3 * M.ntX3 + M.ntZ1 ^ 3 * M.ntX1) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-3))
      (show M.Dt (M.Dt (M.qP 2 - M.qP 1)) = M.Dt (M.Dt (M.qP 2)) - M.Dt (M.Dt (M.qP 1)) from
        M.Dt_sub _ _ ▸ congrArg M.Dt (M.Dt_sub _ _))
    rw [hDt2_c _ (-3), show (-3 + 4 : ℤ) = 1 by omega, show (-3 + 2 : ℤ) = -1 by omega,
        hNP2, hNP1] at hc
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_neg_mul,
      hintP_c_neg3 0 0 1 hr0_3_ge hr0_ge, hintP_c_neg3 3 1 2 hr3_3_ge hr3_ge,
      hintP_c_neg3 1 2 0 hr1_3_ge hr1_ge,
      hext_van hr5_3_ge M.qP_orderTop_nonneg 2 3 (-3) (by omega),
      hext_van hr4_3_ge M.qP_orderTop_nonneg 1 3 (-3) (by omega),
      Int.cast_neg, Int.cast_one] at hc
    dsimp only [ntX1, ntX2, ntX3, ntZ1, ntZ2, ntZ3] at hc ⊢
    simp only [HahnSeries.coeff_sub]
    linear_combination -4 * hc
  have hx3_c1 : (M.qP 0 - M.qP 2).coeff 1 =
      -4 * (-2 * M.ntZ3 ^ 3 * M.ntX3 + M.ntZ1 ^ 3 * M.ntX1 + M.ntZ2 ^ 3 * M.ntX2) := by
    have hsum1 : (M.qP 1 - M.qP 0).coeff 1 + (M.qP 2 - M.qP 1).coeff 1 +
        (M.qP 0 - M.qP 2).coeff 1 = 0 := by
      rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add,
          show (M.qP 1 - M.qP 0) + (M.qP 2 - M.qP 1) + (M.qP 0 - M.qP 2) = 0 by ring,
          HahnSeries.coeff_zero]
    rw [hx1_c1, hx2_c1] at hsum1
    linear_combination hsum1
  -- Evaluate `(qM j - qM i).coeff 3` from `[z^{-1}]` of `Dt^2 (qM j - qM i)`:
  have hintM_c_neg1 : ∀ (e : Fin 6) (i j : Fin 4),
      (((-3 : ℤ)) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop →
      ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      ((2 : ℤ) : WithTop ℤ) ≤ (M.qM j - M.qM i).orderTop →
      (((M.r e) ^ 3) * (M.qM j - M.qM i)).coeff (-1) =
        ((M.r e).coeff (-1)) ^ 3 * (M.qM j - M.qM i).coeff 2 := by
    intro e i j hr3_e hre hM_ge
    rw [show (-1 : ℤ) = -3 + 2 + (0 : ℕ) by omega,
        coeff_mul_of_orderTop_ge hr3_e hM_ge 0, Finset.sum_range_one]
    simp [(hr3_c_neg3 e hre).1]
  have hy1_c3 : (M.qM 1 - M.qM 0).coeff 3 =
      (4 : κ) * (3 : κ)⁻¹ *
        (-2 * M.ntZ1 ^ 3 * M.ntY1 + M.ntZ2 ^ 3 * M.ntY2 + M.ntZ3 ^ 3 * M.ntY3) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-1))
      (show M.Dt (M.Dt (M.qM 1 - M.qM 0)) = M.Dt (M.Dt (M.qM 1)) - M.Dt (M.Dt (M.qM 0)) from
        M.Dt_sub _ _ ▸ congrArg M.Dt (M.Dt_sub _ _))
    rw [hDt2_c _ (-1), show (-1 + 4 : ℤ) = 3 by omega, show (-1 + 2 : ℤ) = 1 by omega,
        hNM1, hNM0] at hc
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_neg_mul,
      hintM_c_neg1 0 0 1 hr0_3_ge hr0_ge hqM0_ge,
      hintM_c_neg1 3 1 2 hr3_3_ge hr3_ge hqM3_ge,
      hintM_c_neg1 1 2 0 hr1_3_ge hr1_ge hqM1_ge,
      hext_van hr4_3_ge M.qM_orderTop_nonneg 1 3 (-1) (by omega),
      hext_van hr2_3_ge M.qM_orderTop_nonneg 0 3 (-1) (by omega),
      Int.cast_one, Int.cast_ofNat] at hc
    dsimp only [ntY1, ntY2, ntY3, ntZ1, ntZ2, ntZ3] at hc ⊢
    simp only [HahnSeries.coeff_sub]
    linear_combination (4 : κ) * (3 : κ)⁻¹ * hc
  have hy2_c3 : (M.qM 2 - M.qM 1).coeff 3 =
      (4 : κ) * (3 : κ)⁻¹ *
        (-2 * M.ntZ2 ^ 3 * M.ntY2 + M.ntZ3 ^ 3 * M.ntY3 + M.ntZ1 ^ 3 * M.ntY1) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-1))
      (show M.Dt (M.Dt (M.qM 2 - M.qM 1)) = M.Dt (M.Dt (M.qM 2)) - M.Dt (M.Dt (M.qM 1)) from
        M.Dt_sub _ _ ▸ congrArg M.Dt (M.Dt_sub _ _))
    rw [hDt2_c _ (-1), show (-1 + 4 : ℤ) = 3 by omega, show (-1 + 2 : ℤ) = 1 by omega,
        hNM2, hNM1] at hc
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, coeff_neg_mul,
      hintM_c_neg1 0 0 1 hr0_3_ge hr0_ge hqM0_ge,
      hintM_c_neg1 3 1 2 hr3_3_ge hr3_ge hqM3_ge,
      hintM_c_neg1 1 2 0 hr1_3_ge hr1_ge hqM1_ge,
      hext_van hr5_3_ge M.qM_orderTop_nonneg 2 3 (-1) (by omega),
      hext_van hr4_3_ge M.qM_orderTop_nonneg 1 3 (-1) (by omega),
      Int.cast_one, Int.cast_ofNat] at hc
    dsimp only [ntY1, ntY2, ntY3, ntZ1, ntZ2, ntZ3] at hc ⊢
    simp only [HahnSeries.coeff_sub]
    linear_combination (4 : κ) * (3 : κ)⁻¹ * hc
  have hy3_c3 : (M.qM 0 - M.qM 2).coeff 3 =
      (4 : κ) * (3 : κ)⁻¹ *
        (-2 * M.ntZ3 ^ 3 * M.ntY3 + M.ntZ1 ^ 3 * M.ntY1 + M.ntZ2 ^ 3 * M.ntY2) := by
    have hsum3 : (M.qM 1 - M.qM 0).coeff 3 + (M.qM 2 - M.qM 1).coeff 3 +
        (M.qM 0 - M.qM 2).coeff 3 = 0 := by
      rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add,
          show (M.qM 1 - M.qM 0) + (M.qM 2 - M.qM 1) + (M.qM 0 - M.qM 2) = 0 by ring,
          HahnSeries.coeff_zero]
    rw [hy1_c3, hy2_c3] at hsum3
    linear_combination hsum3
  -- Evaluate `[z^{-2}]` of `((r e)^3 * (qP j - qP i))` using `hZr_inv e` at `z^1`:
  have hintP_c_neg2 : ∀ (e : Fin 6) (i j : Fin 4) (Dx Dy : κ),
      M.ZL e = (M.qP j - M.qP i) * (M.qM j - M.qM i) →
      (((-3 : ℤ)) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop →
      ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      ((2 : ℤ) : WithTop ℤ) ≤ (M.qM j - M.qM i).orderTop →
      (M.qP j - M.qP i).coeff 0 * (M.qM j - M.qM i).coeff 2 * ((M.r e).coeff (-1)) ^ 2 = 1 →
      (M.qM j - M.qM i).coeff 2 ≠ 0 →
      (M.qP j - M.qP i).coeff 1 = -4 * Dx →
      (M.qM j - M.qM i).coeff 3 = (4 : κ) * (3 : κ)⁻¹ * Dy →
      (((M.r e) ^ 3) * (M.qP j - M.qP i)).coeff (-2) =
        2 * ((M.r e).coeff (-1)) ^ 3 *
          ((M.qM j - M.qM i).coeff 2 * Dx - (M.qP j - M.qP i).coeff 0 * Dy) *
          ((M.qM j - M.qM i).coeff 2)⁻¹ := by
    intro e i j Dx Dy hZ hr3_e hre hM_ge hxyz hy_ne hxc1 hyc3
    have hP_ge := orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i)
    have hZ_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [hZ, show (2 : ℤ) = 0 + 2 by omega]; exact orderTop_mul_ge hP_ge hM_ge
    have hr2_ge : ((-2 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 : ℤ) = -1 + -1 by omega]; exact orderTop_mul_ge hre hre
    have hZ_c2 : (M.ZL e).coeff 2 = (M.qP j - M.qP i).coeff 0 * (M.qM j - M.qM i).coeff 2 := by
      rw [hZ, show (2 : ℤ) = 0 + 2 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hP_ge hM_ge 0, Finset.sum_range_one]
      simp
    have hZ_c3 : (M.ZL e).coeff 3 =
        (M.qP j - M.qP i).coeff 0 * (M.qM j - M.qM i).coeff 3 +
          (M.qP j - M.qP i).coeff 1 * (M.qM j - M.qM i).coeff 2 := by
      rw [hZ, show (3 : ℤ) = 0 + 2 + (1 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hP_ge hM_ge 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hr2_c2 : ((M.r e) ^ 2).coeff (-2) = ((M.r e).coeff (-1)) ^ 2 := by
      rw [sq, show (-2 : ℤ) = -1 + -1 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hre hre 0, Finset.sum_range_one]
      simp [sq]
    have hr2_c1 : ((M.r e) ^ 2).coeff (-1) = 2 * (M.r e).coeff (-1) * (M.r e).coeff 0 := by
      rw [sq, show (-1 : ℤ) = -1 + -1 + (1 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hre hre 1, Finset.sum_range_succ, Finset.sum_range_one]
      simp; ring
    have hZr1 := congrArg (fun f : LaurentSeries κ => f.coeff 1) (M.hZr_inv e)
    change (M.ZL e * (M.r e) ^ 2).coeff 1 = (1 : LaurentSeries κ).coeff 1 at hZr1
    have h1_c1 : (1 : LaurentSeries κ).coeff 1 = 0 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (by omega)]
    have hZr1_lhs := coeff_mul_of_orderTop_ge hZ_ge hr2_ge 1
    simp only [Nat.cast_one, show (2 + -2 + 1 : ℤ) = 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, tsub_self, Nat.reduceSub,
      show (2 + 1 : ℤ) = 3 by omega, show (-2 + 1 : ℤ) = -1 by omega,
      show (2 + 0 : ℤ) = 2 by omega, show (-2 + 0 : ℤ) = -2 by omega] at hZr1_lhs
    rw [h1_c1, hZr1_lhs, hZ_c2, hZ_c3, hr2_c2, hr2_c1, hxc1, hyc3] at hZr1
    have hlhs_c := coeff_mul_of_orderTop_ge hr3_e hP_ge 1
    simp only [Nat.cast_one,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, add_zero, tsub_self, Nat.reduceSub,
      show (-3 + 1 : ℤ) = -2 by omega] at hlhs_c
    rw [hlhs_c, (hr3_c_neg3 e hre).1, (hr3_c_neg3 e hre).2, hxc1]
    apply mul_right_cancel₀ hy_ne
    rw [mul_assoc _ ((M.qM j - M.qM i).coeff 2)⁻¹,
      inv_mul_cancel₀ hy_ne, mul_one]
    linear_combination (3 / 2 : κ) * (M.r e).coeff (-1) * hZr1
  have hE1 := hintP_c_neg2 0 0 1 _ _ (M.ZL_eq_qP_sub_mul_qM_sub 0) hr0_3_ge hr0_ge hqM0_ge
    hxyz1 hy1_ne hx1_c1 hy1_c3
  have hE2 := hintP_c_neg2 3 1 2 _ _ (M.ZL_eq_qP_sub_mul_qM_sub 3) hr3_3_ge hr3_ge hqM3_ge
    hxyz2 hy2_ne hx2_c1 hy2_c3
  have hE3 := hintP_c_neg2 1 2 0 _ _
    (by rw [M.ZL_eq_qP_sub_mul_qM_sub 1]; dsimp [sqDistPair, Matrix.cons_val]; ring) hr1_3_ge hr1_ge hqM1_ge
    hxyz3 hy3_ne hx3_c1 hy3_c3
  -- `[z^{-2}]` of `Dt^2 (qP i)` vanishes for `i = 0, 1`:
  have hDt2_neg2 : ∀ f : LaurentSeries κ, (M.Dt (M.Dt f)).coeff (-2) = 0 := fun f => by
    rw [hDt2_c f (-2)]; norm_num
  have hcP1 := congrArg (fun f : LaurentSeries κ => f.coeff (-2)) hNP1
  rw [hDt2_neg2, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_neg_mul,
      hext_van hr4_3_ge M.qP_orderTop_nonneg 1 3 (-2) (by omega), add_zero, hE1, hE2] at hcP1
  have hcP0 := congrArg (fun f : LaurentSeries κ => f.coeff (-2)) hNP0
  rw [hDt2_neg2, HahnSeries.coeff_add, HahnSeries.coeff_sub,
      hext_van hr2_3_ge M.qP_orderTop_nonneg 0 3 (-2) (by omega), add_zero, hE1, hE3] at hcP0
  dsimp only [ntX1, ntX2, ntX3, ntY1, ntY2, ntY3, ntZ1, ntZ2, ntZ3] at hcP1 hcP0 hx_sum hy_sum ⊢
  refine ⟨hx1_c1, hx2_c1, hx3_c1, hy1_c3, hy2_c3, hy3_c3, ?_, ?_⟩
  · linear_combination hcP1 -
      (2 * ((M.r 0).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qM 1 - M.qM 0).coeff 2 * ((M.qM 1 - M.qM 0).coeff 2)⁻¹) * hx_sum +
      (2 * ((M.r 0).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qP 1 - M.qP 0).coeff 0 * ((M.qM 1 - M.qM 0).coeff 2)⁻¹) * hy_sum +
      (2 * ((M.r 3).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qM 2 - M.qM 1).coeff 2 * ((M.qM 2 - M.qM 1).coeff 2)⁻¹) * hx_sum -
      (2 * ((M.r 3).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qP 2 - M.qP 1).coeff 0 * ((M.qM 2 - M.qM 1).coeff 2)⁻¹) * hy_sum
  · linear_combination -hcP1 - hcP0 -
      (2 * ((M.r 3).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qM 2 - M.qM 1).coeff 2 * ((M.qM 2 - M.qM 1).coeff 2)⁻¹) * hx_sum +
      (2 * ((M.r 3).coeff (-1)) ^ 3 * ((M.r 1).coeff (-1)) ^ 3 *
        (M.qP 2 - M.qP 1).coeff 0 * ((M.qM 2 - M.qM 1).coeff 2)⁻¹) * hy_sum -
      (2 * ((M.r 1).coeff (-1)) ^ 3 *
        (((M.r 0).coeff (-1)) ^ 3 * (M.qM 1 - M.qM 0).coeff 2 +
         ((M.r 3).coeff (-1)) ^ 3 * (M.qM 2 - M.qM 1).coeff 2) *
        ((M.qM 0 - M.qM 2).coeff 2)⁻¹) * hx_sum +
      (2 * ((M.r 1).coeff (-1)) ^ 3 *
        (((M.r 0).coeff (-1)) ^ 3 * (M.qP 1 - M.qP 0).coeff 0 +
         ((M.r 3).coeff (-1)) ^ 3 * (M.qP 2 - M.qP 1).coeff 0) *
        ((M.qM 0 - M.qM 2).coeff 2)⁻¹) * hy_sum

/-- **Algebraic Profile Trichotomy at an Order-`1/2` Nontrue Triangle (`0 sorry`):** -/
theorem IsNontrueTriangle.profile_trichotomy {M : FiniteInertialLaurentModel κ}
    (hM : M.IsNontrueTriangle) :
    let q := M.ntZ1 * M.ntZ2 + M.ntZ2 * M.ntZ3 + M.ntZ3 * M.ntZ1
    let s := M.ntZ1 * M.ntZ2 * M.ntZ3
    let W := M.ntY1 * M.ntX2 - M.ntX1 * M.ntY2
    let k1 := M.ntZ1 ^ 3
    let k2 := M.ntZ2 ^ 3
    let k3 := M.ntZ3 ^ 3
    (q = 0) ∨
    (W = 0 ∧ q ^ 3 + 8 * s ^ 2 = 0) ∨
    (W ≠ 0 ∧ k2 - k3 ≠ 0 ∧ k3 - k1 ≠ 0 ∧ k1 - k2 ≠ 0 ∧
      (∃ cy : κ, cy ≠ 0 ∧
        M.ntY1 = cy * k1 * (k2 - k3) ∧
        M.ntY2 = cy * k2 * (k3 - k1) ∧
        M.ntY3 = cy * k3 * (k1 - k2)) ∧
      q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0) := by
  dsimp only
  obtain ⟨hx_sum, hy_sum, hz_sum, hxyz1, hxyz2, hxyz3, _⟩ := hM.leading_relations
  obtain ⟨hx1_ne, hx2_ne, hx3_ne, hy1_ne, hy2_ne, hy3_ne, hz1_ne, hz2_ne, hz3_ne⟩ :=
    hM.leading_nonzero
  obtain ⟨_, _, _, _, _, _, hres12, hres23⟩ := hM.first_edge_coeffs_and_resonance
  set W := M.ntY1 * M.ntX2 - M.ntX1 * M.ntY2
  set q := M.ntZ1 * M.ntZ2 + M.ntZ2 * M.ntZ3 + M.ntZ3 * M.ntZ1
  set s := M.ntZ1 * M.ntZ2 * M.ntZ3
  set k1 := M.ntZ1 ^ 3
  set k2 := M.ntZ2 ^ 3
  set k3 := M.ntZ3 ^ 3
  by_cases hW : W = 0
  · -- Proportional columns (`W = 0`): Heron clearing gives `q * (q^3 + 8 s^2) = 0`:
    let lam : κ := M.ntY1 * (M.ntX1)⁻¹
    have hy1_eq : M.ntY1 = lam * M.ntX1 := by dsimp [lam]; rw [inv_mul_cancel_right₀ hx1_ne]
    have hy2_eq : M.ntY2 = lam * M.ntX2 := by
      dsimp [lam]
      have h : M.ntX1 * M.ntY2 = M.ntY1 * M.ntX2 := by
        dsimp [W] at hW; linear_combination -hW
      calc M.ntY2 = (M.ntX1 * M.ntY2) * (M.ntX1)⁻¹ := by
            rw [mul_comm M.ntX1, mul_inv_cancel_right₀ hx1_ne]
        _ = M.ntY1 * (M.ntX1)⁻¹ * M.ntX2 := by rw [h]; ring
    have hy3_eq : M.ntY3 = lam * M.ntX3 := by
      have h3 : M.ntY3 = -M.ntY1 - M.ntY2 := by linear_combination hy_sum
      have hx3 : M.ntX3 = -M.ntX1 - M.ntX2 := by linear_combination hx_sum
      rw [h3, hy1_eq, hy2_eq, hx3]; ring
    have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0, zero_mul] at hy1_eq; exact hy1_ne hy1_eq
    have hb1 : lam * M.ntX1 ^ 2 * s ^ 2 = (M.ntZ2 * M.ntZ3) ^ 2 := by
      dsimp [s]
      have h := hxyz1; rw [hy1_eq] at h
      linear_combination (M.ntZ2 * M.ntZ3) ^ 2 * h
    have hb2 : lam * M.ntX2 ^ 2 * s ^ 2 = (M.ntZ3 * M.ntZ1) ^ 2 := by
      dsimp [s]
      have h := hxyz2; rw [hy2_eq] at h
      linear_combination (M.ntZ3 * M.ntZ1) ^ 2 * h
    have hb3 : lam * M.ntX3 ^ 2 * s ^ 2 = (M.ntZ1 * M.ntZ2) ^ 2 := by
      dsimp [s]
      have h := hxyz3; rw [hy3_eq] at h
      linear_combination (M.ntZ1 * M.ntZ2) ^ 2 * h
    have hheron_x : 2 * (M.ntX1 ^ 4 + M.ntX2 ^ 4 + M.ntX3 ^ 4) -
        (M.ntX1 ^ 2 + M.ntX2 ^ 2 + M.ntX3 ^ 2) ^ 2 = 0 := by
      have hx3 : M.ntX3 = -(M.ntX1 + M.ntX2) := by linear_combination hx_sum
      rw [hx3]; ring
    have hheron_z : 2 * ((M.ntZ2 * M.ntZ3) ^ 4 + (M.ntZ3 * M.ntZ1) ^ 4 + (M.ntZ1 * M.ntZ2) ^ 4) -
        ((M.ntZ2 * M.ntZ3) ^ 2 + (M.ntZ3 * M.ntZ1) ^ 2 + (M.ntZ1 * M.ntZ2) ^ 2) ^ 2 = 0 := by
      have hb1_4 : (M.ntZ2 * M.ntZ3) ^ 4 = (lam * M.ntX1 ^ 2 * s ^ 2) ^ 2 := by
        linear_combination ((M.ntZ2 * M.ntZ3) ^ 2 + lam * M.ntX1 ^ 2 * s ^ 2) * (-hb1)
      have hb2_4 : (M.ntZ3 * M.ntZ1) ^ 4 = (lam * M.ntX2 ^ 2 * s ^ 2) ^ 2 := by
        linear_combination ((M.ntZ3 * M.ntZ1) ^ 2 + lam * M.ntX2 ^ 2 * s ^ 2) * (-hb2)
      have hb3_4 : (M.ntZ1 * M.ntZ2) ^ 4 = (lam * M.ntX3 ^ 2 * s ^ 2) ^ 2 := by
        linear_combination ((M.ntZ1 * M.ntZ2) ^ 2 + lam * M.ntX3 ^ 2 * s ^ 2) * (-hb3)
      rw [hb1_4, hb2_4, hb3_4, ← hb1, ← hb2, ← hb3]
      linear_combination (lam ^ 2 * s ^ 4) * hheron_x
    rw [finite_triangle_degenerate_clearing hz_sum] at hheron_z
    rcases mul_eq_zero.mp hheron_z with hq0 | hq3
    · exact Or.inl hq0
    · exact Or.inr (Or.inl ⟨hW, hq3⟩)
  · -- Independent columns (`W ≠ 0`):
    have h2W_ne : 2 * W ≠ 0 := mul_ne_zero (by norm_num) hW
    let E1 : κ := 2 * W * k1 * (k2 - k3) * (M.ntY1)⁻¹
    by_cases hE0 : E1 = 0
    · -- All three cubes equal (`k1 = k2 = k3`), hence `q = 0`:
      have hk23 : k2 - k3 = 0 := by
        dsimp [E1] at hE0
        rcases mul_eq_zero.mp hE0 with h | hyi
        · rcases mul_eq_zero.mp h with h' | hk
          · exfalso
            rcases mul_eq_zero.mp h' with h2w | hk1
            · exact h2W_ne h2w
            · exact pow_ne_zero 3 hz1_ne hk1
          · exact hk
        · exact absurd hyi (inv_ne_zero hy1_ne)
      have hE2_0 : 2 * W * k2 * (k3 - k1) * (M.ntY2)⁻¹ = 0 := by rw [← hres12]; exact hE0
      have hk31 : k3 - k1 = 0 := by
        rcases mul_eq_zero.mp hE2_0 with h | hyi
        · rcases mul_eq_zero.mp h with h' | hk
          · exfalso
            rcases mul_eq_zero.mp h' with h2w | hk2
            · exact h2W_ne h2w
            · exact pow_ne_zero 3 hz2_ne hk2
          · exact hk
        · exact absurd hyi (inv_ne_zero hy2_ne)
      have h3zq' : 3 * M.ntZ1 * q = 0 := by
        dsimp only [q, k1, k2, k3] at hk23 hk31 ⊢
        linear_combination
          (2 * M.ntZ1 ^ 2 + M.ntZ1 * M.ntZ2 + M.ntZ1 * M.ntZ3 - M.ntZ2 ^ 2 -
            M.ntZ3 ^ 2 + M.ntZ2 * M.ntZ3) * hz_sum + hk23 + 2 * hk31
      exact Or.inl ((mul_eq_zero.mp h3zq').resolve_left
        (mul_ne_zero (by norm_num) hz1_ne))
    · -- All three cubes distinct (`E1 ≠ 0`), `y_i = cy * k_i * (k_j - k_ℓ)`:
      let cy : κ := 2 * W * E1⁻¹
      have hcy_ne : cy ≠ 0 := mul_ne_zero h2W_ne (inv_ne_zero hE0)
      have hE2_eq : 2 * W * k2 * (k3 - k1) * (M.ntY2)⁻¹ = E1 := hres12.symm
      have hE3_eq : 2 * W * k3 * (k1 - k2) * (M.ntY3)⁻¹ = E1 :=
        hres23.symm.trans hres12.symm
      have hy1_c : M.ntY1 = cy * k1 * (k2 - k3) := by
        dsimp [cy]
        have h1 : E1 * M.ntY1 = 2 * W * k1 * (k2 - k3) := by
          dsimp [E1]; rw [inv_mul_cancel_right₀ hy1_ne]
        calc M.ntY1 = E1⁻¹ * (E1 * M.ntY1) := by rw [inv_mul_cancel_left₀ hE0]
          _ = 2 * W * E1⁻¹ * k1 * (k2 - k3) := by rw [h1]; ring
      have hy2_c : M.ntY2 = cy * k2 * (k3 - k1) := by
        dsimp [cy]
        have h2 : E1 * M.ntY2 = 2 * W * k2 * (k3 - k1) := by
          rw [← hE2_eq, inv_mul_cancel_right₀ hy2_ne]
        calc M.ntY2 = E1⁻¹ * (E1 * M.ntY2) := by rw [inv_mul_cancel_left₀ hE0]
          _ = 2 * W * E1⁻¹ * k2 * (k3 - k1) := by rw [h2]; ring
      have hy3_c : M.ntY3 = cy * k3 * (k1 - k2) := by
        dsimp [cy]
        have h3 : E1 * M.ntY3 = 2 * W * k3 * (k1 - k2) := by
          rw [← hE3_eq, inv_mul_cancel_right₀ hy3_ne]
        calc M.ntY3 = E1⁻¹ * (E1 * M.ntY3) := by rw [inv_mul_cancel_left₀ hE0]
          _ = 2 * W * E1⁻¹ * k3 * (k1 - k2) := by rw [h3]; ring
      have hk23_ne : k2 - k3 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy1_c; exact hy1_ne hy1_c
      have hk31_ne : k3 - k1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy2_c; exact hy2_ne hy2_c
      have hk12_ne : k1 - k2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy3_c; exact hy3_ne hy3_c
      -- Clear `x1 + x2 + x3 = 0` using `x_i * y_i * z_i^2 = 1`:
      have hx1_clr : M.ntX1 * (cy * M.ntZ1 ^ 5 * (k2 - k3)) = 1 := by
        have h := hxyz1; rw [hy1_c] at h; dsimp [k1] at h; linear_combination h
      have hx2_clr : M.ntX2 * (cy * M.ntZ2 ^ 5 * (k3 - k1)) = 1 := by
        have h := hxyz2; rw [hy2_c] at h; dsimp [k2] at h; linear_combination h
      have hx3_clr : M.ntX3 * (cy * M.ntZ3 ^ 5 * (k1 - k2)) = 1 := by
        have h := hxyz3; rw [hy3_c] at h; dsimp [k3] at h; linear_combination h
      have hclear :
          M.ntZ2 ^ 5 * M.ntZ3 ^ 5 * (k3 - k1) * (k1 - k2) +
            M.ntZ3 ^ 5 * M.ntZ1 ^ 5 * (k1 - k2) * (k2 - k3) +
            M.ntZ1 ^ 5 * M.ntZ2 ^ 5 * (k2 - k3) * (k3 - k1) = 0 := by
        linear_combination
          (cy * M.ntZ1 ^ 5 * M.ntZ2 ^ 5 * M.ntZ3 ^ 5 * (k2 - k3) * (k3 - k1) * (k1 - k2)) * hx_sum -
          (M.ntZ2 ^ 5 * M.ntZ3 ^ 5 * (k3 - k1) * (k1 - k2)) * hx1_clr -
          (M.ntZ3 ^ 5 * M.ntZ1 ^ 5 * (k1 - k2) * (k2 - k3)) * hx2_clr -
          (M.ntZ1 ^ 5 * M.ntZ2 ^ 5 * (k2 - k3) * (k3 - k1)) * hx3_clr
      dsimp [k1, k2, k3] at hclear
      rw [finite_triangle_distinct_clearing hz_sum] at hclear
      have hq_prod : q ^ 2 * (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4) = 0 :=
        neg_eq_zero.mp hclear
      rcases mul_eq_zero.mp hq_prod with hq2 | hq6
      · exact Or.inl (eq_zero_of_pow_eq_zero hq2)
      · exact Or.inr (Or.inr ⟨hW, hk23_ne, hk31_ne, hk12_ne,
          ⟨cy, hcy_ne, hy1_c, hy2_c, hy3_c⟩, hq6⟩)

/-! ## 3. Exclusion of `q = 0` at a Nontrue Triangle & Master Profile Reduction (`0 sorry`) -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
/-- **Exclusion of the Cubic-Root (`q = 0`) Nontrue Triangle Profile (`0 sorry`):** -/
theorem IsNontrueTriangle.qProf_ne_zero [IsAlgClosed κ]
    {M : FiniteInertialLaurentModel κ} (hM : M.IsNontrueTriangle) :
    M.ntZ1 * M.ntZ2 + M.ntZ2 * M.ntZ3 + M.ntZ3 * M.ntZ1 ≠ 0 := by
  intro hq0
  obtain ⟨hx_sum, hy_sum, hz_sum, hxyz1, hxyz2, hxyz3,
    hr0_ge, hr3_ge, hr1_ge, hr2_ge, hr4_ge, hr5_ge,
    hqM0_ge, hqM3_ge, hqM1_ge⟩ := hM.leading_relations
  obtain ⟨hx1_ne, hx2_ne, hx3_ne, hy1_ne, hy2_ne, hy3_ne, hz1_ne, hz2_ne, hz3_ne⟩ :=
    hM.leading_nonzero
  obtain ⟨hx1_c1, hx2_c1, hx3_c1, hy1_c3, hy2_c3, hy3_c3, _, _⟩ :=
    hM.first_edge_coeffs_and_resonance
  -- 1. Extract primitive cube root `ω_x = ω^2` (`ω_x^2 + ω_x + 1 = 0`):
  let ω : κ := M.ntZ2 * (M.ntZ1)⁻¹
  have hz2_eq : M.ntZ2 = ω * M.ntZ1 := by dsimp [ω]; rw [inv_mul_cancel_right₀ hz1_ne]
  have hz3_eq : M.ntZ3 = -(1 + ω) * M.ntZ1 := by
    have h3 : M.ntZ3 = -M.ntZ1 - M.ntZ2 := by linear_combination hz_sum
    rw [h3, hz2_eq]; ring
  have hω_eq : ω ^ 2 + ω + 1 = 0 := by
    have hq' := hq0; rw [hz2_eq, hz3_eq] at hq'
    have hfac : -(M.ntZ1 ^ 2) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hq'
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hz1_ne))
  let ω_x : κ := ω ^ 2
  have hωx_eq : ω_x ^ 2 + ω_x + 1 = 0 := by
    dsimp [ω_x]; linear_combination (ω ^ 2 - ω + 1) * hω_eq
  have hz_vec : M.ntZ2 = ω_x ^ 2 * M.ntZ1 ∧ M.ntZ3 = ω_x * M.ntZ1 := by
    refine ⟨?_, ?_⟩
    · rw [hz2_eq]; dsimp only [ω_x]; linear_combination ((-ω ^ 2 + ω) * M.ntZ1) * hω_eq
    · rw [hz3_eq]; dsimp only [ω_x]; linear_combination -M.ntZ1 * hω_eq
  let k0 : κ := M.ntZ1 ^ 3
  have hk0_ne : k0 ≠ 0 := pow_ne_zero 3 hz1_ne
  have hk_all : M.ntZ1 ^ 3 = k0 ∧ M.ntZ2 ^ 3 = k0 ∧ M.ntZ3 ^ 3 = k0 := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [hz2_eq]; dsimp only [k0]
      linear_combination ((ω - 1) * M.ntZ1 ^ 3) * hω_eq
    · rw [hz_vec.2]; dsimp only [k0]
      linear_combination ((ω_x - 1) * M.ntZ1 ^ 3) * hωx_eq
  -- 2. Show `(ntX1, ntX2, ntX3) = ntX1 * (1, ω_x, ω_x^2)` and `(ntY1, ntY2, ntY3) = ntY1 * (1, ω_x, ω_x^2)`:
  let ξ : κ := M.ntX2 * (M.ntX1)⁻¹
  have hx2_ξ : M.ntX2 = ξ * M.ntX1 := by dsimp only [ξ]; rw [inv_mul_cancel_right₀ hx1_ne]
  have hx3_ξ : M.ntX3 = -(1 + ξ) * M.ntX1 := by
    have h3 : M.ntX3 = -M.ntX1 - M.ntX2 := by linear_combination hx_sum
    rw [h3, hx2_ξ]; ring
  have hξ_ne : ξ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hx2_ξ; exact hx2_ne hx2_ξ
  have h1ξ_ne : 1 + ξ ≠ 0 := fun h0 => by
    rw [h0, neg_zero, zero_mul] at hx3_ξ; exact hx3_ne hx3_ξ
  have hξ_eq : ξ = ω_x := by
    have hy1_rel : M.ntY1 * (M.ntX1 * M.ntZ1 ^ 2) = 1 := by linear_combination hxyz1
    have hy2_rel' : M.ntY2 * (ξ * M.ntX1 * M.ntZ1 ^ 2) = ω_x ^ 2 := by
      have h := hxyz2; rw [hx2_ξ, hz_vec.1] at h
      linear_combination ω_x ^ 2 * h -
        (ξ * M.ntX1 * M.ntY2 * M.ntZ1 ^ 2 * (ω_x ^ 4 - ω_x ^ 3 + ω_x - 1)) * hωx_eq
    have hy3_rel : M.ntY3 * ((1 + ξ) * M.ntX1 * M.ntZ1 ^ 2) = -ω_x := by
      have h := hxyz3; rw [hx3_ξ, hz_vec.2] at h
      linear_combination -ω_x * h -
        ((1 + ξ) * M.ntX1 * M.ntY3 * M.ntZ1 ^ 2 * (ω_x - 1)) * hωx_eq
    have hquad : (ξ - ω_x) ^ 2 = 0 := by
      linear_combination
        (ξ * (1 + ξ) * M.ntX1 * M.ntZ1 ^ 2) * hy_sum -
        (ξ * (1 + ξ)) * hy1_rel -
        (1 + ξ) * hy2_rel' -
        ξ * hy3_rel -
        ξ * hωx_eq
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hquad)
  have hx2_eq : M.ntX2 = ω_x * M.ntX1 := by rwa [hξ_eq] at hx2_ξ
  have hx3_eq : M.ntX3 = ω_x ^ 2 * M.ntX1 := by
    rw [hξ_eq] at hx3_ξ; rw [hx3_ξ]; linear_combination -M.ntX1 * hωx_eq
  let γ : κ := M.ntY1 * (M.ntX1)⁻¹
  have hγ_ne : γ ≠ 0 := mul_ne_zero hy1_ne (inv_ne_zero hx1_ne)
  have hy1_eq : M.ntY1 = γ * M.ntX1 := by dsimp only [γ]; rw [inv_mul_cancel_right₀ hx1_ne]
  have hy2_eq : M.ntY2 = γ * M.ntX2 := by
    have h1 := hxyz1; have h2 := hxyz2
    rw [hy1_eq] at h1
    rw [hx2_eq, hz_vec.1] at h2
    have hcube : ω_x ^ 3 = 1 := by linear_combination (ω_x - 1) * hωx_eq
    have hsix : ω_x ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hcube, one_pow]
    have hw : ω_x ≠ 0 := fun h => by simp [h] at hcube
    rw [hx2_eq]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hw hx1_ne) (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hw) hz1_ne)))
    calc
      (ω_x * M.ntX1 * (ω_x ^ 2 * M.ntZ1) ^ 2) * M.ntY2 = 1 := by linear_combination h2
      _ = (ω_x * M.ntX1 * (ω_x ^ 2 * M.ntZ1) ^ 2) * (γ * (ω_x * M.ntX1)) := by
        calc
          1 = (M.ntX1 * (γ * M.ntX1) * M.ntZ1 ^ 2) * ω_x ^ 6 := by rw [h1, hsix, one_mul]
          _ = _ := by ring
  have hy3_eq : M.ntY3 = γ * M.ntX3 := by
    have h3 : M.ntY3 = -M.ntY1 - M.ntY2 := by linear_combination hy_sum
    have hx3' : M.ntX3 = -M.ntX1 - M.ntX2 := by linear_combination hx_sum
    rw [h3, hy1_eq, hy2_eq, hx3']; ring
  -- 3. Triple-centered Laurent series `uP_i, uM_i` (`i = 0, 1, 2`) and exterior `WP, WM`:
  let uP : Fin 3 → LaurentSeries κ := fun i =>
    M.qP ⟨i.1, by omega⟩ + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3
  let uM : Fin 3 → LaurentSeries κ := fun i =>
    M.qM ⟨i.1, by omega⟩ + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3
  let WP : LaurentSeries κ := HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qP 3
  let WM : LaurentSeries κ := HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qM 3
  have hsum_qP4 : M.qP 0 + M.qP 1 + M.qP 2 + M.qP 3 = 0 := by
    have h := M.sum_qP_eq_zero; rw [Fin.sum_univ_four] at h; linear_combination h
  have hsum_qM4 : M.qM 0 + M.qM 1 + M.qM 2 + M.qM 3 = 0 := by
    have h := M.sum_qM_eq_zero; rw [Fin.sum_univ_four] at h; linear_combination h
  have hc3_inv : (3 : LaurentSeries κ) * HahnSeries.C ((3 : κ)⁻¹) = 1 := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3, ← map_mul,
        mul_inv_cancel₀ (by norm_num), map_one]
  have hc43 : (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) : LaurentSeries κ) =
      1 + HahnSeries.C ((3 : κ)⁻¹) := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), ← map_add]; congr 1; norm_num
  have huP_sum : uP 0 + uP 1 + uP 2 = 0 := by
    change (M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) +
      (M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) +
      (M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) = 0
    linear_combination hsum_qP4 + (M.qP 3) * hc3_inv
  have huM_sum : uM 0 + uM 1 + uM 2 = 0 := by
    change (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) +
      (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) +
      (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) = 0
    linear_combination hsum_qM4 + (M.qM 3) * hc3_inv
  have huP_diff01 : uP 1 - uP 0 = M.qP 1 - M.qP 0 := by
    change (M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) -
      (M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) = M.qP 1 - M.qP 0; ring
  have huP_diff12 : uP 2 - uP 1 = M.qP 2 - M.qP 1 := by
    change (M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) -
      (M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) = M.qP 2 - M.qP 1; ring
  have huP_diff20 : uP 0 - uP 2 = M.qP 0 - M.qP 2 := by
    change (M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) -
      (M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) = M.qP 0 - M.qP 2; ring
  have huM_diff01 : uM 1 - uM 0 = M.qM 1 - M.qM 0 := by
    change (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
      (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) = M.qM 1 - M.qM 0; ring
  have huM_diff12 : uM 2 - uM 1 = M.qM 2 - M.qM 1 := by
    change (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
      (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) = M.qM 2 - M.qM 1; ring
  have huM_diff20 : uM 0 - uM 2 = M.qM 0 - M.qM 2 := by
    change (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
      (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) = M.qM 0 - M.qM 2; ring
  have hextP_diff : ∀ i : Fin 3, M.qP 3 - M.qP ⟨i.1, by omega⟩ = WP - uP i := fun i => by
    dsimp only [WP, uP]; rw [hc43]; ring
  have hextM_diff : ∀ i : Fin 3, M.qM 3 - M.qM ⟨i.1, by omega⟩ = WM - uM i := fun i => by
    dsimp only [WM, uM]; rw [hc43]; ring
  have huM_eq0 : uM 0 = HahnSeries.C ((3 : κ)⁻¹) * ((M.qM 0 - M.qM 2) - (M.qM 1 - M.qM 0)) := by
    change M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3 =
      HahnSeries.C ((3 : κ)⁻¹) * ((M.qM 0 - M.qM 2) - (M.qM 1 - M.qM 0))
    linear_combination (HahnSeries.C ((3 : κ)⁻¹)) * hsum_qM4 - (M.qM 0) * hc3_inv
  have huM_ge2 : ∀ i : Fin 3, ((2 : ℤ) : WithTop ℤ) ≤ (uM i).orderTop := by
    have h0 : ((2 : ℤ) : WithTop ℤ) ≤ (uM 0).orderTop := by
      rw [huM_eq0]
      simpa using orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹)) (orderTop_sub_ge hqM1_ge hqM0_ge)
    intro i; fin_cases i
    · exact h0
    · change ((2 : ℤ) : WithTop ℤ) ≤ (uM 1).orderTop
      have hrew : uM 1 = uM 0 + (M.qM 1 - M.qM 0) := by rw [← huM_diff01]; ring
      rw [hrew]; exact orderTop_add_ge h0 hqM0_ge
    · change ((2 : ℤ) : WithTop ℤ) ≤ (uM 2).orderTop
      have hrew : uM 2 = uM 0 - (M.qM 0 - M.qM 2) := by rw [← huM_diff20]; ring
      rw [hrew]; exact orderTop_sub_ge h0 hqM1_ge
  have huP_ge0 : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (uP i).orderTop := fun i => by
    dsimp only [uP]
    exact orderTop_add_ge (M.qP_orderTop_nonneg _)
      (by simpa using orderTop_mul_ge (orderTop_C_nonneg ((3 : κ)⁻¹)) (M.qP_orderTop_nonneg 3))
  have hWP_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ WP.orderTop := by
    dsimp only [WP]
    simpa using orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹)) (M.qP_orderTop_nonneg 3)
  have hWM_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ WM.orderTop := by
    dsimp only [WM]
    simpa using orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹)) (M.qM_orderTop_nonneg 3)
  -- Centered positions `X0 i, Y0 i`:
  let X0 : Fin 3 → κ := fun i => (uP i).coeff 0
  let Y0 : Fin 3 → κ := fun i => (uM i).coeff 2
  have hX0_sum : X0 0 + X0 1 + X0 2 = 0 := by
    dsimp only [X0]; rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huP_sum, HahnSeries.coeff_zero]
  have hY0_sum : Y0 0 + Y0 1 + Y0 2 = 0 := by
    dsimp only [Y0]; rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huM_sum, HahnSeries.coeff_zero]
  have hX0_vec : X0 1 = ω_x * X0 0 ∧ X0 2 = ω_x ^ 2 * X0 0 ∧ X0 0 ≠ 0 := by
    have hd01 : X0 1 - X0 0 = M.ntX1 := by
      dsimp only [X0, ntX1]; rw [← HahnSeries.coeff_sub, huP_diff01]
    have hd12 : X0 2 - X0 1 = ω_x * M.ntX1 := by
      dsimp only [X0]; rw [← HahnSeries.coeff_sub, huP_diff12]; exact hx2_eq
    have h0_val : (ω_x - 1) * X0 0 = M.ntX1 :=
      mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0) (by
        linear_combination
          (2 - 2 * ω_x) * hd01 + (1 - ω_x) * hd12 + (ω_x - 1) * hX0_sum - M.ntX1 * hωx_eq)
    have h0_ne : X0 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h0_val; exact hx1_ne h0_val.symm
    refine ⟨?_, ?_, h0_ne⟩
    · linear_combination hd01 - h0_val
    · linear_combination hd01 + hd12 - (ω_x + 1) * h0_val
  have hY0_vec : ∀ i : Fin 3, Y0 i = γ * X0 i := by
    have hd01 : Y0 1 - Y0 0 = γ * (X0 1 - X0 0) := by
      dsimp only [Y0, X0]
      rw [← HahnSeries.coeff_sub, ← HahnSeries.coeff_sub, huM_diff01, huP_diff01]
      exact hy1_eq
    have hd12 : Y0 2 - Y0 1 = γ * (X0 2 - X0 1) := by
      dsimp only [Y0, X0]
      rw [← HahnSeries.coeff_sub, ← HahnSeries.coeff_sub, huM_diff12, huP_diff12]
      exact hy2_eq
    intro i; fin_cases i
    · change Y0 0 = γ * X0 0
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hY0_sum - γ * hX0_sum - 2 * hd01 - hd12)
    · change Y0 1 = γ * X0 1
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hY0_sum - γ * hX0_sum + hd01 - hd12)
    · change Y0 2 = γ * X0 2
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hY0_sum - γ * hX0_sum + hd01 + 2 * hd12)
  have hX0_sq_sum : X0 0 ^ 2 + X0 1 ^ 2 + X0 2 ^ 2 = 0 := by
    rw [hX0_vec.1, hX0_vec.2.1]; linear_combination (X0 0 ^ 2 * (ω_x ^ 2 - ω_x + 1)) * hωx_eq
  have hXY0_sum : X0 0 * Y0 0 + X0 1 * Y0 1 + X0 2 * Y0 2 = 0 := by
    rw [hY0_vec 0, hY0_vec 1, hY0_vec 2]; linear_combination γ * hX0_sq_sum
  have hY0_sq_sum : Y0 0 ^ 2 + Y0 1 ^ 2 + Y0 2 ^ 2 = 0 := by
    rw [hY0_vec 0, hY0_vec 1, hY0_vec 2]; linear_combination (γ ^ 2) * hX0_sq_sum
  -- First interior corrections `X1_i = 12 k0 X0_i`, `Y1_i = -4 k0 Y0_i`:
  have hX1_vec : ∀ i : Fin 3, (uP i).coeff 1 = 12 * k0 * X0 i := by
    have hsum1 : (uP 0).coeff 1 + (uP 1).coeff 1 + (uP 2).coeff 1 = 0 := by
      rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huP_sum, HahnSeries.coeff_zero]
    have hd01 : (uP 1).coeff 1 - (uP 0).coeff 1 = 12 * k0 * (X0 1 - X0 0) := by
      rw [← HahnSeries.coeff_sub, huP_diff01, hx1_c1, hk_all.1, hk_all.2.1, hk_all.2.2]
      have hd : X0 1 - X0 0 = M.ntX1 := by dsimp only [X0, ntX1]; rw [← HahnSeries.coeff_sub, huP_diff01]
      rw [hd]; linear_combination (-4 * k0) * hx_sum
    have hd12 : (uP 2).coeff 1 - (uP 1).coeff 1 = 12 * k0 * (X0 2 - X0 1) := by
      rw [← HahnSeries.coeff_sub, huP_diff12, hx2_c1, hk_all.1, hk_all.2.1, hk_all.2.2]
      have hd : X0 2 - X0 1 = M.ntX2 := by dsimp only [X0, ntX2]; rw [← HahnSeries.coeff_sub, huP_diff12]
      rw [hd]; linear_combination (-4 * k0) * hx_sum
    intro i; fin_cases i
    · change (uP 0).coeff 1 = 12 * k0 * X0 0
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum1 - 12 * k0 * hX0_sum - 2 * hd01 - hd12)
    · change (uP 1).coeff 1 = 12 * k0 * X0 1
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum1 - 12 * k0 * hX0_sum + hd01 - hd12)
    · change (uP 2).coeff 1 = 12 * k0 * X0 2
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum1 - 12 * k0 * hX0_sum + hd01 + 2 * hd12)
  have hY1_vec : ∀ i : Fin 3, (uM i).coeff 3 = -4 * k0 * Y0 i := by
    have hsum3 : (uM 0).coeff 3 + (uM 1).coeff 3 + (uM 2).coeff 3 = 0 := by
      rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huM_sum, HahnSeries.coeff_zero]
    have h3_inv : (3 : κ) * (3 : κ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    have hd01 : (uM 1).coeff 3 - (uM 0).coeff 3 = -4 * k0 * (Y0 1 - Y0 0) := by
      rw [← HahnSeries.coeff_sub, huM_diff01, hy1_c3, hk_all.1, hk_all.2.1, hk_all.2.2]
      have hd : Y0 1 - Y0 0 = M.ntY1 := by dsimp only [Y0, ntY1]; rw [← HahnSeries.coeff_sub, huM_diff01]
      rw [hd]; linear_combination ((4 : κ) * (3 : κ)⁻¹ * k0) * hy_sum - (4 * k0 * M.ntY1) * h3_inv
    have hd12 : (uM 2).coeff 3 - (uM 1).coeff 3 = -4 * k0 * (Y0 2 - Y0 1) := by
      rw [← HahnSeries.coeff_sub, huM_diff12, hy2_c3, hk_all.1, hk_all.2.1, hk_all.2.2]
      have hd : Y0 2 - Y0 1 = M.ntY2 := by dsimp only [Y0, ntY2]; rw [← HahnSeries.coeff_sub, huM_diff12]
      rw [hd]; linear_combination ((4 : κ) * (3 : κ)⁻¹ * k0) * hy_sum - (4 * k0 * M.ntY2) * h3_inv
    intro i; fin_cases i
    · change (uM 0).coeff 3 = -4 * k0 * Y0 0
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum3 + 4 * k0 * hY0_sum - 2 * hd01 - hd12)
    · change (uM 1).coeff 3 = -4 * k0 * Y0 1
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum3 + 4 * k0 * hY0_sum + hd01 - hd12)
    · change (uM 2).coeff 3 = -4 * k0 * Y0 2
      exact mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        (by linear_combination hsum3 + 4 * k0 * hY0_sum + hd01 + 2 * hd12)
  -- 4. Inertia decomposition `uP 0 * uM 0 + uP 1 * uM 1 + uP 2 * uM 2 + C(3/4) * WP * WM = 1`:
  have hc34_mul : (HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) : LaurentSeries κ) *
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) =
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) := by
    rw [← map_mul, ← map_mul]; congr 1; norm_num
  have hc13_3 : (3 : LaurentSeries κ) * HahnSeries.C ((3 : κ)⁻¹) * HahnSeries.C ((3 : κ)⁻¹) =
      HahnSeries.C ((3 : κ)⁻¹) := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3, ← map_mul, ← map_mul]
    congr 1; norm_num
  have h1_p_13 : (1 : LaurentSeries κ) + HahnSeries.C ((3 : κ)⁻¹) =
      HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) := hc43.symm
  have hinertia_split :
      uP 0 * uM 0 + uP 1 * uM 1 + uP 2 * uM 2 +
        HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) * (WP * WM) = 1 := by
    have hI := M.sum_qP_mul_qM_eq_one; rw [Fin.sum_univ_four] at hI
    change (M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) +
      (M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) +
      (M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) +
      HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) *
        ((HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qP 3) * (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qM 3)) = 1
    linear_combination hI +
      (HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) * hsum_qP4 +
      (HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * hsum_qM4 +
      (M.qP 3 * M.qM 3) * hc34_mul +
      (M.qP 3 * M.qM 3) * hc13_3 -
      (M.qP 3 * M.qM 3) * h1_p_13
  let a : κ := WP.coeff 0
  let b : κ := WM.coeff 0
  have hab : (3 : κ) * (4 : κ)⁻¹ * (a * b) = 1 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) hinertia_split
    have hu0 : ∀ i : Fin 3, (uP i * uM i).coeff 0 = 0 := fun i =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 0 + 2)).trans_le
          (orderTop_mul_ge (huP_ge0 i) (huM_ge2 i)))
    have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
    simp only [HahnSeries.coeff_add, hu0, zero_add, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, h1_c0] at hc
    rw [show (0 : ℤ) = 0 + 0 + (0 : ℕ) by omega,
        coeff_mul_of_orderTop_ge hWP_ge0 hWM_ge0 0, Finset.sum_range_one] at hc
    simpa [a, b] using hc
  have ha_ne : a ≠ 0 := fun h0 => by rw [h0, zero_mul, mul_zero] at hab; exact zero_ne_one hab
  have hb_ne : b ≠ 0 := fun h0 => by rw [h0, mul_zero, mul_zero] at hab; exact zero_ne_one hab
  -- 5. Exterior signed reciprocals `κ_ext i := (M.r (extEdge i)).coeff 0`:
  let extE : Fin 3 → Fin 6 := ![2, 4, 5]
  have hext0 : extE 0 = 2 := rfl
  have hext1 : extE 1 = 4 := rfl
  have hext2 : extE 2 = 5 := rfl
  let κ_ext : Fin 3 → κ := fun i => (M.r (extE i)).coeff 0
  have hr_ext_ge : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (M.r (extE i)).orderTop := by
    intro i; fin_cases i <;> [exact hr2_ge; exact hr4_ge; exact hr5_ge]
  have hr3_ext_ge : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ ((M.r (extE i)) ^ 3).orderTop := by
    intro i
    rw [show (M.r (extE i)) ^ 3 = M.r (extE i) * (M.r (extE i) * M.r (extE i)) by ring,
        show (0 : ℤ) = 0 + (0 + 0) by omega]
    exact orderTop_mul_ge (hr_ext_ge i) (orderTop_mul_ge (hr_ext_ge i) (hr_ext_ge i))
  have hZL_ext : ∀ i : Fin 3, M.ZL (extE i) = (WP - uP i) * (WM - uM i) := by
    intro i; fin_cases i
    · rw [M.ZL_eq_qP_sub_mul_qM_sub]; dsimp only [extE, sqDistPair, Matrix.cons_val]; exact congrArg₂ (· * ·) (hextP_diff 0) (hextM_diff 0)
    · rw [M.ZL_eq_qP_sub_mul_qM_sub]; dsimp only [extE, sqDistPair, Matrix.cons_val]; exact congrArg₂ (· * ·) (hextP_diff 1) (hextM_diff 1)
    · rw [M.ZL_eq_qP_sub_mul_qM_sub]; dsimp only [extE, sqDistPair, Matrix.cons_val]; exact congrArg₂ (· * ·) (hextP_diff 2) (hextM_diff 2)
  have huM_c0 : ∀ i : Fin 3, (uM i).coeff 0 = 0 := fun i =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2)).trans_le (huM_ge2 i))
  have huM_c1 : ∀ i : Fin 3, (uM i).coeff 1 = 0 := fun i =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2)).trans_le (huM_ge2 i))
  have hκ_ext_sq : ∀ i : Fin 3, (a - X0 i) * b * (κ_ext i) ^ 2 = 1 := by
    intro i
    have h1 := congrArg (fun f : LaurentSeries κ => f.coeff 0) (M.hZr_inv (extE i))
    have hZ_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.ZL (extE i)).orderTop := by
      rw [hZL_ext i]
      simpa using orderTop_mul_ge (orderTop_sub_ge hWP_ge0 (huP_ge0 i))
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2)).trans (huM_ge2 i)))
    have hr2_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r (extE i)) ^ 2).orderTop := by
      rw [sq]; simpa using orderTop_mul_ge (hr_ext_ge i) (hr_ext_ge i)
    have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
    have hmul0 := coeff_mul_of_orderTop_ge hZ_ge hr2_ge 0
    simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hmul0
    change (M.ZL (extE i) * (M.r (extE i)) ^ 2).coeff 0 = (1 : LaurentSeries κ).coeff 0 at h1
    rw [h1_c0, hmul0] at h1
    change (M.ZL (extE i)).coeff 0 * ((M.r (extE i)) ^ 2).coeff 0 = 1 at h1
    have hZ_c0 : (M.ZL (extE i)).coeff 0 = (a - X0 i) * b := by
      rw [hZL_ext i]
      have hm := coeff_mul_of_orderTop_ge (orderTop_sub_ge hWP_ge0 (huP_ge0 i))
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i))) 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
      rw [hm]; simp [a, b, X0, huM_c0 i]
    have hr2_c0 : ((M.r (extE i)) ^ 2).coeff 0 = (κ_ext i) ^ 2 := by
      rw [sq]
      have hm := coeff_mul_of_orderTop_ge (hr_ext_ge i) (hr_ext_ge i) 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
      rw [hm]; simp [κ_ext, sq]
    rw [hZ_c0, hr2_c0] at h1; exact h1
  -- 6. Exterior `WP, WM` coefficients at `1, 2, 3, 4` from `hNewton_plus 3` and `hNewton_minus 3`:
  have hDt2_c : ∀ (f : LaurentSeries κ) (n : ℤ),
      (M.Dt (M.Dt f)).coeff n =
        ((4 : κ)⁻¹ * ((n + 4 : ℤ) : κ) * ((n + 2 : ℤ) : κ)) * f.coeff (n + 4) := fun f n => by
    rw [hM.hnorm.coeff_Dt_sq f n, hM.hm_t]; norm_num
  have hNP3 : M.Dt (M.Dt WP) = -(HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) *
      ((M.r 2) ^ 3 * (WP - uP 0) + (M.r 4) ^ 3 * (WP - uP 1) + (M.r 5) ^ 3 * (WP - uP 2))) := by
    dsimp only [WP]
    rw [M.Dt_C_mul, M.Dt_C_mul]
    have h := M.hNewton_plus 3
    change M.Dt (M.Dt (M.qP 3)) =
        ∑ j ∈ Finset.univ.erase (3 : Fin 4), (M.r (edgeOfPair 3 j)) ^ 3 * (M.qP j - M.qP 3) at h
    have hs : (Finset.univ.erase (3 : Fin 4)) = ({0, 1, 2} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp only [edgeOfPair]
    have h0 := hextP_diff 0; have h1 := hextP_diff 1; have h2 := hextP_diff 2
    change M.qP 3 - M.qP 0 = _ at h0
    change M.qP 3 - M.qP 1 = _ at h1
    change M.qP 3 - M.qP 2 = _ at h2
    linear_combination
      -(HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 2) ^ 3) * h0 -
      (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 4) ^ 3) * h1 -
      (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 5) ^ 3) * h2
  have hNM3 : M.Dt (M.Dt WM) = -(HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) *
      ((M.r 2) ^ 3 * (WM - uM 0) + (M.r 4) ^ 3 * (WM - uM 1) + (M.r 5) ^ 3 * (WM - uM 2))) := by
    dsimp only [WM]
    rw [M.Dt_C_mul, M.Dt_C_mul]
    have h := M.hNewton_minus 3
    change M.Dt (M.Dt (M.qM 3)) =
        ∑ j ∈ Finset.univ.erase (3 : Fin 4), (M.r (edgeOfPair 3 j)) ^ 3 * (M.qM j - M.qM 3) at h
    have hs : (Finset.univ.erase (3 : Fin 4)) = ({0, 1, 2} : Finset (Fin 4)) := by decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    rw [h]; dsimp only [edgeOfPair]
    have h0 := hextM_diff 0; have h1 := hextM_diff 1; have h2 := hextM_diff 2
    change M.qM 3 - M.qM 0 = _ at h0
    change M.qM 3 - M.qM 1 = _ at h1
    change M.qM 3 - M.qM 2 = _ at h2
    linear_combination
      -(HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 2) ^ 3) * h0 -
      (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 4) ^ 3) * h1 -
      (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * (M.r 5) ^ 3) * h2
  have hNP3_rhs_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt WP)).orderTop := by
    rw [hNP3, orderTop_neg_eq]
    have ht0 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 2) ^ 3 * (WP - uP 0)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 0) (orderTop_sub_ge hWP_ge0 (huP_ge0 0))
    have ht1 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 4) ^ 3 * (WP - uP 1)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 1) (orderTop_sub_ge hWP_ge0 (huP_ge0 1))
    have ht2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * (WP - uP 2)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 2) (orderTop_sub_ge hWP_ge0 (huP_ge0 2))
    simpa using orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹))
      (orderTop_add_ge (orderTop_add_ge ht0 ht1) ht2)
  have hNM3_rhs_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt WM)).orderTop := by
    rw [hNM3, orderTop_neg_eq]
    have ht0 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 2) ^ 3 * (WM - uM 0)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 0)
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 0)))
    have ht1 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 4) ^ 3 * (WM - uM 1)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 1)
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 1)))
    have ht2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3 * (WM - uM 2)).orderTop := by
      simpa only [hext0, hext1, hext2, WithTop.coe_zero, add_zero] using orderTop_mul_ge (hr3_ext_ge 2)
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 2)))
    simpa using orderTop_mul_ge (orderTop_C_nonneg ((4 : κ) * (3 : κ)⁻¹))
      (orderTop_add_ge (orderTop_add_ge ht0 ht1) ht2)
  have hWP_c1 : WP.coeff 1 = 0 := by
    have hc : (M.Dt (M.Dt WP)).coeff (-3) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hNP3_rhs_ge0)
    rw [hDt2_c WP (-3), show (-3 + 4 : ℤ) = 1 by omega] at hc
    norm_num at hc; exact hc
  have hWP_c3 : WP.coeff 3 = 0 := by
    have hc : (M.Dt (M.Dt WP)).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hNP3_rhs_ge0)
    rw [hDt2_c WP (-1), show (-1 + 4 : ℤ) = 3 by omega] at hc
    norm_num at hc; exact hc
  have hWM_c1 : WM.coeff 1 = 0 := by
    have hc : (M.Dt (M.Dt WM)).coeff (-3) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hNM3_rhs_ge0)
    rw [hDt2_c WM (-3), show (-3 + 4 : ℤ) = 1 by omega] at hc
    norm_num at hc; exact hc
  have hWM_c3 : WM.coeff 3 = 0 := by
    have hc : (M.Dt (M.Dt WM)).coeff (-1) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hNM3_rhs_ge0)
    rw [hDt2_c WM (-1), show (-1 + 4 : ℤ) = 3 by omega] at hc
    norm_num at hc; exact hc
  have hr3_ext_c0 : ∀ i : Fin 3, ((M.r (extE i)) ^ 3).coeff 0 = (κ_ext i) ^ 3 := by
    intro i
    have hr2_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r (extE i)) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hr_ext_ge i) (hr_ext_ge i)
    have hr2_c0 : ((M.r (extE i)) ^ 2).coeff 0 = (κ_ext i) ^ 2 := by
      rw [sq, show (0 : ℤ) = 0 + 0 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge (hr_ext_ge i) (hr_ext_ge i) 0, Finset.sum_range_one]
      simp [κ_ext, sq]
    rw [show (M.r (extE i)) ^ 3 = (M.r (extE i)) ^ 2 * M.r (extE i) by ring,
        show (0 : ℤ) = 0 + 0 + (0 : ℕ) by omega,
        coeff_mul_of_orderTop_ge hr2_ge (hr_ext_ge i) 0, Finset.sum_range_one]
    simp [hr2_c0, κ_ext]; ring
  have hWP_c4 : WP.coeff 4 = -((2 : κ) * (3 : κ)⁻¹) *
      ((κ_ext 0) ^ 3 * (a - X0 0) + (κ_ext 1) ^ 3 * (a - X0 1) + (κ_ext 2) ^ 3 * (a - X0 2)) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) hNP3
    rw [hDt2_c WP 0, show (0 + 4 : ℤ) = 4 by omega, show (0 + 2 : ℤ) = 2 by omega] at hc
    rw [HahnSeries.coeff_neg, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_add, HahnSeries.coeff_add] at hc
    have ht : ∀ i : Fin 3, (((M.r (extE i)) ^ 3) * (WP - uP i)).coeff 0 =
        (κ_ext i) ^ 3 * (a - X0 i) := fun i => by
      have hm := coeff_mul_of_orderTop_ge (hr3_ext_ge i) (orderTop_sub_ge hWP_ge0 (huP_ge0 i)) 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
      rw [hm]; simp [hr3_ext_c0 i, a, X0]
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    simp only [hext0, hext1, hext2] at h0 h1 h2
    rw [h0, h1, h2] at hc
    norm_num at hc
    linear_combination (2 : κ)⁻¹ * hc
  have hWM_c4 : WM.coeff 4 = -((2 : κ) * (3 : κ)⁻¹) *
      b * ((κ_ext 0) ^ 3 + (κ_ext 1) ^ 3 + (κ_ext 2) ^ 3) := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) hNM3
    rw [hDt2_c WM 0, show (0 + 4 : ℤ) = 4 by omega, show (0 + 2 : ℤ) = 2 by omega] at hc
    rw [HahnSeries.coeff_neg, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        HahnSeries.coeff_add, HahnSeries.coeff_add] at hc
    have ht : ∀ i : Fin 3, (((M.r (extE i)) ^ 3) * (WM - uM i)).coeff 0 = (κ_ext i) ^ 3 * b :=
      fun i => by
      have hm := coeff_mul_of_orderTop_ge (hr3_ext_ge i)
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i))) 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
      rw [hm]; simp [hr3_ext_c0 i, b, huM_c0 i]
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    simp only [hext0, hext1, hext2] at h0 h1 h2
    rw [h0, h1, h2] at hc
    norm_num at hc
    linear_combination (2 : κ)⁻¹ * hc
  -- 7. Exterior velocity product `(3/4) * VP * VM = L_κ ^ 2`:
  let VP : κ := WP.coeff 2
  let VM : κ := WM.coeff 2
  let U_κ : κ := algebraMap ℂ κ (M.U0 : ℂ)
  let L_κ : κ := algebraMap ℂ κ (M.L0 : ℂ)
  let i_κ : κ := algebraMap ℂ κ Complex.I
  have hi_sq : i_κ ^ 2 = -1 := by
    dsimp [i_κ]; rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have haVM_add_bVP : a * VM + VP * b = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 2) hinertia_split
    have h1_c2 : (1 : LaurentSeries κ).coeff 2 = 0 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (by omega)]
    rw [h1_c2, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
    have hu2 : ∀ i : Fin 3, (uP i * uM i).coeff 2 = X0 i * Y0 i := fun i => by
      rw [show (2 : ℤ) = 0 + 2 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge (huP_ge0 i) (huM_ge2 i) 0, Finset.sum_range_one]
      simp [X0, Y0]
    rw [hu2 0, hu2 1, hu2 2,
        show (2 : ℤ) = 0 + 0 + (2 : ℕ) by omega,
        coeff_mul_of_orderTop_ge hWP_ge0 hWM_ge0 2,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, tsub_zero,
      Nat.reduceSub, hWP_c1, hWM_c1, mul_zero, add_zero] at hc
    dsimp [a, b, VP, VM] at hc ⊢
    have hsub : (3 : κ) * (4 : κ)⁻¹ * (WP.coeff 0 * WM.coeff 2 + WP.coeff 2 * WM.coeff 0) = 0 := by
      linear_combination hc - hXY0_sum
    exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hAng_split :
      (uP 0 * M.Dt (uM 0) - uM 0 * M.Dt (uP 0)) +
      (uP 1 * M.Dt (uM 1) - uM 1 * M.Dt (uP 1)) +
      (uP 2 * M.Dt (uM 2) - uM 2 * M.Dt (uP 2)) +
      HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) * (WP * M.Dt WM - WM * M.Dt WP) =
        -2 * HahnSeries.C i_κ * HahnSeries.C L_κ := by
    have hA := M.hAngMom
    dsimp only at hA
    rw [Fin.sum_univ_four] at hA
    change (M.qP 0 * M.Dt (M.qM 0) - M.qM 0 * M.Dt (M.qP 0)) +
      (M.qP 1 * M.Dt (M.qM 1) - M.qM 1 * M.Dt (M.qP 1)) +
      (M.qP 2 * M.Dt (M.qM 2) - M.qM 2 * M.Dt (M.qP 2)) +
      (M.qP 3 * M.Dt (M.qM 3) - M.qM 3 * M.Dt (M.qP 3)) =
      -2 * HahnSeries.C i_κ * HahnSeries.C L_κ at hA
    have hDt_qP4 : M.Dt (M.qP 0) + M.Dt (M.qP 1) + M.Dt (M.qP 2) + M.Dt (M.qP 3) = 0 := by
      rw [← M.Dt_add, ← M.Dt_add, ← M.Dt_add, hsum_qP4,
          ← map_zero (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C, map_zero]
    have hDt_qM4 : M.Dt (M.qM 0) + M.Dt (M.qM 1) + M.Dt (M.qM 2) + M.Dt (M.qM 3) = 0 := by
      rw [← M.Dt_add, ← M.Dt_add, ← M.Dt_add, hsum_qM4,
          ← map_zero (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C, map_zero]
    change ((M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * M.Dt (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
        (M.qM 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) * M.Dt (M.qP 0 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3)) +
      ((M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * M.Dt (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
        (M.qM 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) * M.Dt (M.qP 1 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3)) +
      ((M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * M.Dt (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) -
        (M.qM 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) * M.Dt (M.qP 2 + HahnSeries.C ((3 : κ)⁻¹) * M.qP 3)) +
      HahnSeries.C ((3 : κ) * (4 : κ)⁻¹) *
        ((HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qP 3) * M.Dt (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qM 3) -
          (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qM 3) * M.Dt (HahnSeries.C ((4 : κ) * (3 : κ)⁻¹) * M.qP 3)) =
      -2 * HahnSeries.C i_κ * HahnSeries.C L_κ
    simp only [M.Dt_add, M.Dt_C_mul]
    linear_combination hA +
      (HahnSeries.C ((3 : κ)⁻¹) * M.Dt (M.qM 3)) * hsum_qP4 -
      (HahnSeries.C ((3 : κ)⁻¹) * M.qM 3) * hDt_qP4 -
      (HahnSeries.C ((3 : κ)⁻¹) * M.Dt (M.qP 3)) * hsum_qM4 +
      (HahnSeries.C ((3 : κ)⁻¹) * M.qP 3) * hDt_qM4 +
      (M.qP 3 * M.Dt (M.qM 3) - M.qM 3 * M.Dt (M.qP 3)) * hc34_mul +
      (M.qP 3 * M.Dt (M.qM 3) - M.qM 3 * M.Dt (M.qP 3)) * hc13_3 -
      (M.qP 3 * M.Dt (M.qM 3) - M.qM 3 * M.Dt (M.qP 3)) * h1_p_13
  have hDt_c0 : ∀ f : LaurentSeries κ, (M.Dt f).coeff 0 = f.coeff 2 := fun f => by
    rw [hM.hnorm.coeff_Dt f 0, hM.hm_t]; norm_num
  have hDt_ge0_of_ge0 : ∀ {f : LaurentSeries κ}, ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop →
      f.coeff 1 = 0 → ((0 : ℤ) : WithTop ℤ) ≤ (M.Dt f).orderTop := by
    intro f hf hf1
    rw [le_orderTop_iff_coeff_eq_zero]
    intro n hn
    rw [hM.hnorm.coeff_Dt f n, hM.hm_t]
    by_cases hn2 : n + 2 < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hn2).trans_le hf),
          mul_zero]
    · have hcases : n = -2 ∨ n = -1 := by omega
      rcases hcases with rfl | rfl
      · norm_num
      · rw [show (-1 + 2 : ℤ) = 1 by omega, hf1, mul_zero]
  have hVP_VM : (3 : κ) * (4 : κ)⁻¹ * (VP * VM) = L_κ ^ 2 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) hAng_split
    have hDt_uM_ge0 : ∀ i : Fin 3, ((0 : ℤ) : WithTop ℤ) ≤ (M.Dt (uM i)).orderTop := fun i => by
      have h := (M.Dt_orderTop_and_coeff (huM_ge2 i)).1
      rwa [hM.hm_t, show (2 - 2 : ℤ) = 0 by omega] at h
    have hDt_uP_ge_m1 : ∀ i : Fin 3, ((-1 : ℤ) : WithTop ℤ) ≤ (M.Dt (uP i)).orderTop := fun i => by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro n hn
      rw [hM.hnorm.coeff_Dt (uP i) n, hM.hm_t]
      by_cases hn2 : n + 2 < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hn2).trans_le (huP_ge0 i)), mul_zero]
      · have h2 : n = -2 := by omega
        subst h2; norm_num
    have hint_ang : ∀ i : Fin 3, (uP i * M.Dt (uM i) - uM i * M.Dt (uP i)).coeff 0 =
        X0 i * Y0 i := fun i => by
      rw [HahnSeries.coeff_sub]
      have h1 : (uP i * M.Dt (uM i)).coeff 0 = X0 i * Y0 i := by
        have hm := coeff_mul_of_orderTop_ge (huP_ge0 i) (hDt_uM_ge0 i) 0
        simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
        rw [hm]; simp [X0, Y0, hDt_c0 (uM i)]
      have h2 : (uM i * M.Dt (uP i)).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 + -1)).trans_le
            (orderTop_mul_ge (huM_ge2 i) (hDt_uP_ge_m1 i)))
      rw [h1, h2, sub_zero]
    have hDt_WM_ge0 := hDt_ge0_of_ge0 hWM_ge0 hWM_c1
    have hDt_WP_ge0 := hDt_ge0_of_ge0 hWP_ge0 hWP_c1
    have hext_ang : (WP * M.Dt WM - WM * M.Dt WP).coeff 0 = a * VM - b * VP := by
      rw [HahnSeries.coeff_sub]
      have hm1 := coeff_mul_of_orderTop_ge hWP_ge0 hDt_WM_ge0 0
      have hm2 := coeff_mul_of_orderTop_ge hWM_ge0 hDt_WP_ge0 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm1 hm2
      rw [hm1, hm2]; simp [a, b, VP, VM, hDt_c0 WM, hDt_c0 WP]
    have hrhs_ang : ((-2 * HahnSeries.C i_κ * HahnSeries.C L_κ) : LaurentSeries κ).coeff 0 = -2 * i_κ * L_κ := by
      have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2,
            ← map_neg (HahnSeries.C : κ →+* LaurentSeries κ)]
      rw [hneg2, ← map_mul, ← map_mul, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    rw [hrhs_ang] at hc
    simp only [HahnSeries.coeff_add, hint_ang, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, hext_ang, hrhs_ang] at hc
    dsimp only [a, b, VP, VM] at haVM_add_bVP hc ⊢
    have hdiff : (3 : κ) * (4 : κ)⁻¹ * (WP.coeff 0 * WM.coeff 2 - WM.coeff 0 * WP.coeff 2) =
        -2 * i_κ * L_κ := by
      linear_combination hc - hXY0_sum
    have hbVP : (3 : κ) * (4 : κ)⁻¹ * (WM.coeff 0 * WP.coeff 2) = i_κ * L_κ := by
      linear_combination (2 : κ)⁻¹ * ((3 : κ) * (4 : κ)⁻¹ * haVM_add_bVP - hdiff)
    have haVM : (3 : κ) * (4 : κ)⁻¹ * (WP.coeff 0 * WM.coeff 2) = -(i_κ * L_κ) := by
      linear_combination (2 : κ)⁻¹ * ((3 : κ) * (4 : κ)⁻¹ * haVM_add_bVP + hdiff)
    have hprod : ((3 : κ) * (4 : κ)⁻¹ * (WP.coeff 0 * WM.coeff 0)) *
        ((3 : κ) * (4 : κ)⁻¹ * (WP.coeff 2 * WM.coeff 2)) = L_κ ^ 2 := by
      linear_combination
        ((3 : κ) * (4 : κ)⁻¹ * WP.coeff 0 * WM.coeff 2) * hbVP +
        (i_κ * L_κ) * haVM - (L_κ ^ 2) * hi_sq
    dsimp only [a, b] at hab
    rw [hab, one_mul] at hprod; exact hprod
  -- 8. Relative Taylor expansion of interior reciprocals `M.r 0, M.r 3, M.r 1` up to `z^1`:
  have hint_r_taylor : ∀ (e : Fin 6) (i j : Fin 3) (ze : κ),
      M.ZL e = (uP j - uP i) * (uM j - uM i) →
      ((-1 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop →
      ze = (M.r e).coeff (-1) →
      ze ^ 3 = k0 →
      (uP j - uP i).coeff 0 * (uM j - uM i).coeff 2 * ze ^ 2 = 1 →
      (M.r e).coeff 0 = -4 * k0 * ze ∧
      (M.r e).coeff 1 =
        ze * (-((2 : κ)⁻¹) *
          (((uP j - uP i).coeff 2 * (uM j - uM i).coeff 2 +
            (uP j - uP i).coeff 0 * (uM j - uM i).coeff 4) * ze ^ 2 - 48 * k0 ^ 2) +
          (24 : κ) * k0 ^ 2) ∧
      ((M.r e) ^ 3 * (uM j - uM i)).coeff 0 = -16 * k0 ^ 2 * (uM j - uM i).coeff 2 := by
    intro e i j ze hZe hre hze_def hze3 hxyz_e
    have hze_ne : ze ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num), mul_zero] at hxyz_e; exact zero_ne_one hxyz_e
    have hPe_ge : ((0 : ℤ) : WithTop ℤ) ≤ (uP j - uP i).orderTop :=
      orderTop_sub_ge (huP_ge0 j) (huP_ge0 i)
    have hMe_ge : ((2 : ℤ) : WithTop ℤ) ≤ (uM j - uM i).orderTop :=
      orderTop_sub_ge (huM_ge2 j) (huM_ge2 i)
    have hZe_ge : ((2 : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [hZe, show (2 : ℤ) = 0 + 2 by omega]; exact orderTop_mul_ge hPe_ge hMe_ge
    let δ : LaurentSeries κ := HahnSeries.single (-2) (ze ^ 2) * M.ZL e - 1
    let ρ : LaurentSeries κ := HahnSeries.single 1 (ze⁻¹) * M.r e - 1
    have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
    have h1_cne : ∀ {n : ℤ}, n ≠ 0 → (1 : LaurentSeries κ).coeff n = 0 := fun hn => by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne hn]
    have hZe_c2 : (M.ZL e).coeff 2 = (uP j - uP i).coeff 0 * (uM j - uM i).coeff 2 := by
      rw [hZe, show (2 : ℤ) = 0 + 2 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge hPe_ge hMe_ge 0, Finset.sum_range_one]; simp
    have hZe_c3 : (M.ZL e).coeff 3 = 8 * k0 * ((uP j - uP i).coeff 0 * (uM j - uM i).coeff 2) := by
      rw [hZe]
      have hm := coeff_mul_of_orderTop_ge hPe_ge hMe_ge 1
      simp only [Nat.cast_one, show (0 + 2 + 1 : ℤ) = 3 by omega,
        Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_zero, zero_add, tsub_self, Nat.reduceSub,
        show (2 + 1 : ℤ) = 3 by omega] at hm
      rw [hm]
      simp only [HahnSeries.coeff_sub, hX1_vec j, hX1_vec i, hY1_vec j, hY1_vec i]
      dsimp only [X0, Y0]; ring
    have hZe_c4 : (M.ZL e).coeff 4 =
        (uP j - uP i).coeff 2 * (uM j - uM i).coeff 2 +
          (uP j - uP i).coeff 0 * (uM j - uM i).coeff 4 -
          48 * k0 ^ 2 * ((uP j - uP i).coeff 0 * (uM j - uM i).coeff 2) := by
      rw [hZe]
      have hm := coeff_mul_of_orderTop_ge hPe_ge hMe_ge 2
      simp only [Nat.cast_ofNat, show (0 + 2 + 2 : ℤ) = 4 by omega,
        Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_zero, Nat.cast_one, zero_add, tsub_zero,
        Nat.reduceSub, show (2 + 2 : ℤ) = 4 by omega, show (2 + 1 : ℤ) = 3 by omega] at hm
      rw [hm]
      simp only [HahnSeries.coeff_sub, hX1_vec j, hX1_vec i, hY1_vec j, hY1_vec i]
      dsimp only [X0, Y0]; ring
    have hδ_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ δ.orderTop := by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro n hn
      dsimp only [δ]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
      by_cases hn0 : n < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : n - -2 < 2)).trans_le hZe_ge),
            mul_zero, h1_cne (by omega), sub_self]
      · have h0 : n = 0 := by omega
        subst h0
        rw [show (0 - -2 : ℤ) = 2 by omega, hZe_c2, h1_c0]
        linear_combination hxyz_e
    have hρ_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ ρ.orderTop := by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro n hn
      dsimp only [ρ]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
      by_cases hn0 : n < 0
      · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : n - 1 < -1)).trans_le hre),
            mul_zero, h1_cne (by omega), sub_self]
      · have h0 : n = 0 := by omega
        subst h0
        rw [show (0 - 1 : ℤ) = -1 by omega, ← hze_def, inv_mul_cancel₀ hze_ne, h1_c0, sub_self]
    have hrel_δρ : (1 + δ) * (1 + ρ) ^ 2 = 1 := by
      have h1d : 1 + δ = HahnSeries.single (-2) (ze ^ 2) * M.ZL e := by dsimp only [δ]; ring
      have h1r : 1 + ρ = HahnSeries.single 1 (ze⁻¹) * M.r e := by dsimp only [ρ]; ring
      rw [sq (1 + ρ), h1d, h1r]
      have hs : HahnSeries.single (-2) (ze ^ 2) *
          (HahnSeries.single 1 (ze⁻¹) * HahnSeries.single 1 (ze⁻¹)) = 1 := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
            show (-2 + (1 + 1) : ℤ) = 0 by omega,
            show ze ^ 2 * (ze⁻¹ * ze⁻¹) = (ze * ze⁻¹) * (ze * ze⁻¹) by ring,
            mul_inv_cancel₀ hze_ne, one_mul, HahnSeries.single_zero_one]
      calc HahnSeries.single (-2) (ze ^ 2) * M.ZL e *
            (HahnSeries.single 1 (ze⁻¹) * M.r e * (HahnSeries.single 1 (ze⁻¹) * M.r e))
          = (HahnSeries.single (-2) (ze ^ 2) *
              (HahnSeries.single 1 (ze⁻¹) * HahnSeries.single 1 (ze⁻¹))) *
              (M.ZL e * (M.r e) ^ 2) := by ring
        _ = 1 := by rw [hs, one_mul]; exact M.hZr_inv e
    obtain ⟨_, hu_ge2, hv_ge3, hcube_ge2⟩ :=
      rel_inv_sqrt_taylor (le_refl 1) hδ_ge1 hρ_ge1 hrel_δρ
    have hδ_c1 : δ.coeff 1 = 8 * k0 := by
      dsimp only [δ]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
          show (1 - -2 : ℤ) = 3 by omega, hZe_c3, h1_cne (by omega), sub_zero]
      linear_combination (8 * k0) * hxyz_e
    have hδ_c2 : δ.coeff 2 =
        ((uP j - uP i).coeff 2 * (uM j - uM i).coeff 2 +
          (uP j - uP i).coeff 0 * (uM j - uM i).coeff 4) * ze ^ 2 - 48 * k0 ^ 2 := by
      dsimp only [δ]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
          show (2 - -2 : ℤ) = 4 by omega, hZe_c4, h1_cne (by omega), sub_zero]
      linear_combination (-48 * k0 ^ 2) * hxyz_e
    have hρ_c1 : ρ.coeff 1 = -4 * k0 := by
      have hc : (ρ + HahnSeries.C ((2 : κ)⁻¹) * δ).coeff 1 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2 * 1)).trans_le hu_ge2)
      rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ_c1] at hc
      linear_combination hc
    have hρ_c2 : ρ.coeff 2 =
        -((2 : κ)⁻¹) * δ.coeff 2 + (24 : κ) * k0 ^ 2 := by
      have hc : (ρ + HahnSeries.C ((2 : κ)⁻¹) * δ -
          HahnSeries.C ((3 : κ) * (8 : κ)⁻¹) * δ ^ 2).coeff 2 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (2 : ℤ) < 3 * 1)).trans_le hv_ge3)
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
      have hδ2_c2 : (δ ^ 2).coeff 2 = 64 * k0 ^ 2 := by
        rw [sq]
        have hm := coeff_mul_of_orderTop_ge hδ_ge1 hδ_ge1 0
        simp only [Nat.cast_zero, add_zero, show (1 + 1 : ℤ) = 2 by omega,
          Nat.zero_add, Finset.sum_range_one, tsub_zero] at hm
        rw [hm, hδ_c1]; ring
      rw [hδ2_c2] at hc
      linear_combination hc
    have hre_c0 : (M.r e).coeff 0 = -4 * k0 * ze := by
      have h : ρ.coeff 1 = ze⁻¹ * (M.r e).coeff 0 := by
        dsimp only [ρ]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
            show (1 - 1 : ℤ) = 0 by omega, h1_cne (by omega), sub_zero]
      rw [hρ_c1] at h
      calc (M.r e).coeff 0 = ze * (ze⁻¹ * (M.r e).coeff 0) := by
            rw [mul_inv_cancel_left₀ hze_ne]
        _ = -4 * k0 * ze := by rw [← h]; ring
    have hre_c1 : (M.r e).coeff 1 = ze * ρ.coeff 2 := by
      have h : ρ.coeff 2 = ze⁻¹ * (M.r e).coeff 1 := by
        dsimp only [ρ]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
            show (2 - 1 : ℤ) = 1 by omega, h1_cne (by omega), sub_zero]
      calc (M.r e).coeff 1 = ze * (ze⁻¹ * (M.r e).coeff 1) := by
            rw [mul_inv_cancel_left₀ hze_ne]
        _ = ze * ρ.coeff 2 := by rw [← h]
    have hcube_c1 : ((1 + ρ) ^ 3).coeff 1 = -12 * k0 := by
      have hc : ((1 + ρ) ^ 3 - 1 + HahnSeries.C ((3 : κ) * (2 : κ)⁻¹) * δ).coeff 1 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (1 : ℤ) < 2 * 1)).trans_le hcube_ge2)
      rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, h1_cne (by omega), sub_zero,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδ_c1] at hc
      linear_combination hc
    have hr3_eq : (M.r e) ^ 3 = HahnSeries.single (-3) (ze ^ 3) * (1 + ρ) ^ 3 := by
      have h1r : M.r e = HahnSeries.single (-1) ze * (1 + ρ) := by
        have h : 1 + ρ = HahnSeries.single 1 (ze⁻¹) * M.r e := by dsimp only [ρ]; ring
        rw [h, ← mul_assoc, HahnSeries.single_mul_single, show (-1 + 1 : ℤ) = 0 by omega,
            mul_inv_cancel₀ hze_ne, HahnSeries.single_zero_one, one_mul]
      have hs3 : HahnSeries.single (-1 : ℤ) ze *
          (HahnSeries.single (-1 : ℤ) ze * HahnSeries.single (-1 : ℤ) ze) =
          HahnSeries.single (-3 : ℤ) (ze ^ 3) := by
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
            show (-1 + (-1 + -1) : ℤ) = -3 by omega]
        congr 1; ring
      calc (M.r e) ^ 3
          = (HahnSeries.single (-1) ze * (HahnSeries.single (-1) ze * HahnSeries.single (-1) ze)) *
              (1 + ρ) ^ 3 := by rw [h1r]; ring
        _ = HahnSeries.single (-3) (ze ^ 3) * (1 + ρ) ^ 3 := by rw [hs3]
    have h1pρ_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρ) ^ 3).orderTop := by
      have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
      have h1p : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρ).orderTop :=
        orderTop_add_ge h1_nn ((WithTop.coe_le_coe.mpr (by omega)).trans hρ_ge1)
      rw [show (1 + ρ) ^ 3 = (1 + ρ) * ((1 + ρ) * (1 + ρ)) by ring,
          show (0 : ℤ) = 0 + (0 + 0) by omega]
      exact orderTop_mul_ge h1p (orderTop_mul_ge h1p h1p)
    have h1pρ_c0 : ((1 + ρ) ^ 3).coeff 0 = 1 := by
      have h1p : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρ).orderTop := by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]
        exact orderTop_add_ge (orderTop_C_nonneg 1)
          ((WithTop.coe_le_coe.mpr (by omega)).trans hρ_ge1)
      have hc0 : (1 + ρ).coeff 0 = 1 := by
        rw [HahnSeries.coeff_add, h1_c0,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hρ_ge1), add_zero]
      have hc2 : ((1 + ρ) ^ 2).coeff 0 = 1 := by
        rw [sq, show (0 : ℤ) = 0 + 0 + (0 : ℕ) by omega,
            coeff_mul_of_orderTop_ge h1p h1p 0, Finset.sum_range_one]; simp [hc0]
      have h2p : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρ) ^ 2).orderTop := by
        rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1p h1p
      rw [show (1 + ρ) ^ 3 = (1 + ρ) ^ 2 * (1 + ρ) by ring,
          show (0 : ℤ) = 0 + 0 + (0 : ℕ) by omega,
          coeff_mul_of_orderTop_ge h2p h1p 0, Finset.sum_range_one]; simp [hc0, hc2]
    have hforceM_c0 : ((M.r e) ^ 3 * (uM j - uM i)).coeff 0 =
        ze ^ 3 * (-16 * k0 * (uM j - uM i).coeff 2) := by
      rw [hr3_eq, mul_assoc, HahnSeries.coeff_single_mul]
      have hm := coeff_mul_of_orderTop_ge h1pρ_ge0 hMe_ge 1
      simp only [Nat.cast_one, show (0 + 2 + 1 : ℤ) = 3 by omega,
        Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_zero, zero_add, tsub_self, Nat.reduceSub,
        show (2 + 1 : ℤ) = 3 by omega] at hm
      rw [show (0 - -3 : ℤ) = 3 by omega, hm]
      simp only [h1pρ_c0, hcube_c1, HahnSeries.coeff_sub, hY1_vec j, hY1_vec i]
      dsimp only [Y0]; ring
    exact ⟨hre_c0, by rw [hre_c1, hρ_c2, hδ_c2], by rw [hforceM_c0, hze3]; ring⟩
  have hZL_0 : M.ZL 0 = (uP 1 - uP 0) * (uM 1 - uM 0) := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 0]; dsimp only [sqDistPair, Matrix.cons_val]; rw [huP_diff01, huM_diff01]
  have hZL_3 : M.ZL 3 = (uP 2 - uP 1) * (uM 2 - uM 1) := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 3]; dsimp only [sqDistPair, Matrix.cons_val]; rw [huP_diff12, huM_diff12]
  have hZL_1 : M.ZL 1 = (uP 0 - uP 2) * (uM 0 - uM 2) := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 1]; dsimp only [sqDistPair, Matrix.cons_val]; rw [huP_diff20, huM_diff20]; ring
  obtain ⟨hr0_c0, hr0_c1, hfM0_c0⟩ := hint_r_taylor 0 0 1 M.ntZ1 hZL_0 hr0_ge rfl hk_all.1
    (by rw [huP_diff01, huM_diff01]; exact hxyz1)
  obtain ⟨hr3_c0, hr3_c1, hfM3_c0⟩ := hint_r_taylor 3 1 2 M.ntZ2 hZL_3 hr3_ge rfl hk_all.2.1
    (by rw [huP_diff12, huM_diff12]; exact hxyz2)
  obtain ⟨hr1_c0, hr1_c1, hfM1_c0⟩ := hint_r_taylor 1 2 0 M.ntZ3 hZL_1 hr1_ge rfl hk_all.2.2
    (by rw [huP_diff20, huM_diff20]; exact hxyz3)
  -- 9. `[z^0] U`: `U_κ = κ_ext 0 + κ_ext 1 + κ_ext 2`, and `∑ Y0_i * Y2_i = (1/2) γ b Ξ`:
  have hU_c0 : U_κ = κ_ext 0 + κ_ext 1 + κ_ext 2 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) M.hr_sum
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      hr0_c0, hr1_c0, hr3_c0] at hc
    simp only [U_κ, κ_ext, hext0, hext1, hext2] at hc ⊢
    linear_combination -hc - (4 * k0) * hz_sum
  let Ξ : κ := X0 0 * (κ_ext 0) ^ 3 + X0 1 * (κ_ext 1) ^ 3 + X0 2 * (κ_ext 2) ^ 3
  let X2 : Fin 3 → κ := fun i => (uP i).coeff 2
  let Y2 : Fin 3 → κ := fun i => (uM i).coeff 4
  have hX2_sum : X2 0 + X2 1 + X2 2 = 0 := by
    dsimp only [X2]; rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huP_sum, HahnSeries.coeff_zero]
  have hY2_sum : Y2 0 + Y2 1 + Y2 2 = 0 := by
    dsimp only [Y2]; rw [← HahnSeries.coeff_add, ← HahnSeries.coeff_add, huM_sum, HahnSeries.coeff_zero]
  have hX0Y2_pair : X0 0 * Y2 0 + X0 1 * Y2 1 + X0 2 * Y2 2 = (2 : κ)⁻¹ * b * Ξ := by
    have hNM : ∀ i : Fin 4, M.Dt (M.Dt (M.qM i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qM j - M.qM i) :=
      M.hNewton_minus
    have hextM_f : ∀ i : Fin 3, (((M.r (extE i)) ^ 3) * (WM - uM i)).coeff 0 = (κ_ext i) ^ 3 * b :=
      fun i => by
      have hm := coeff_mul_of_orderTop_ge (hr3_ext_ge i)
        (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i))) 0
      simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
      rw [hm]; simp [hr3_ext_c0 i, b, huM_c0 i]
    have hNM0 : (M.Dt (M.Dt (M.qM 0))).coeff 0 =
        -16 * k0 ^ 2 * (M.ntY1 - M.ntY3) + (κ_ext 0) ^ 3 * b := by
      have h := hNM 0
      have hs : (Finset.univ.erase (0 : Fin 4)) = ({1, 2, 3} : Finset (Fin 4)) := by decide
      rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) h
      simp only [show edgeOfPair 0 1 = 0 from rfl, show edgeOfPair 0 2 = 1 from rfl, show edgeOfPair 0 3 = 2 from rfl] at hc
      have he0 := hextM_f 0; simp only [hext0, hext1, hext2] at he0
      have hd0 : M.qM 3 - M.qM 0 = WM - uM 0 := hextM_diff 0
      rw [show M.qM 1 - M.qM 0 = uM 1 - uM 0 from huM_diff01.symm,
          show M.qM 2 - M.qM 0 = -(uM 0 - uM 2) by rw [huM_diff20]; ring,
          hd0, mul_neg, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg,
          hfM0_c0, hfM1_c0, he0, huM_diff01, huM_diff20] at hc
      dsimp only [ntY1, ntY3]; linear_combination hc
    have hNM1 : (M.Dt (M.Dt (M.qM 1))).coeff 0 =
        -16 * k0 ^ 2 * (M.ntY2 - M.ntY1) + (κ_ext 1) ^ 3 * b := by
      have h := hNM 1
      have hs : (Finset.univ.erase (1 : Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) h
      simp only [show edgeOfPair 1 0 = 0 from rfl, show edgeOfPair 1 2 = 3 from rfl, show edgeOfPair 1 3 = 4 from rfl] at hc
      have he1 := hextM_f 1; simp only [hext0, hext1, hext2] at he1
      have hd1 : M.qM 3 - M.qM 1 = WM - uM 1 := hextM_diff 1
      rw [show M.qM 0 - M.qM 1 = -(uM 1 - uM 0) by rw [huM_diff01]; ring,
          show M.qM 2 - M.qM 1 = uM 2 - uM 1 from huM_diff12.symm,
          hd1, mul_neg, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg,
          hfM0_c0, hfM3_c0, he1, huM_diff01, huM_diff12] at hc
      dsimp only [ntY1, ntY2]; linear_combination hc
    have hNM2 : (M.Dt (M.Dt (M.qM 2))).coeff 0 =
        -16 * k0 ^ 2 * (M.ntY3 - M.ntY2) + (κ_ext 2) ^ 3 * b := by
      have h := hNM 2
      have hs : (Finset.univ.erase (2 : Fin 4)) = ({0, 1, 3} : Finset (Fin 4)) := by decide
      rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff 0) h
      simp only [show edgeOfPair 2 0 = 1 from rfl, show edgeOfPair 2 1 = 3 from rfl, show edgeOfPair 2 3 = 5 from rfl] at hc
      have he2 := hextM_f 2; simp only [hext0, hext1, hext2] at he2
      have hd2 : M.qM 3 - M.qM 2 = WM - uM 2 := hextM_diff 2
      rw [show M.qM 0 - M.qM 2 = uM 0 - uM 2 from huM_diff20.symm,
          show M.qM 1 - M.qM 2 = -(uM 2 - uM 1) by rw [huM_diff12]; ring,
          hd2, mul_neg, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg,
          hfM1_c0, hfM3_c0, he2, huM_diff20, huM_diff12] at hc
      dsimp only [ntY2, ntY3]; linear_combination hc
    have huM_c4_rel : ∀ i : Fin 3,
        2 * Y2 i = (M.Dt (M.Dt (M.qM ⟨i.1, by omega⟩))).coeff 0 +
          (2 : κ)⁻¹ * WM.coeff 4 := by
      intro i
      have h : M.Dt (M.Dt (uM i)) =
          M.Dt (M.Dt (M.qM ⟨i.1, by omega⟩)) + HahnSeries.C ((4 : κ)⁻¹) * M.Dt (M.Dt WM) := by
        dsimp only [uM, WM]
        rw [M.Dt_add, M.Dt_add, M.Dt_C_mul, M.Dt_C_mul, M.Dt_C_mul, M.Dt_C_mul,
            ← mul_assoc, ← map_mul, show (4 : κ)⁻¹ * (4 * (3 : κ)⁻¹) = (3 : κ)⁻¹ by norm_num]
      have hcoeff (f : LaurentSeries κ) : (M.Dt (M.Dt f)).coeff 0 = 2 * f.coeff 4 := by
        convert hDt2_c f 0 using 1 <;> norm_num
      have hrhs : (M.Dt (M.Dt (M.qM ⟨i.1, by omega⟩)) + HahnSeries.C ((4 : κ)⁻¹) * M.Dt (M.Dt WM)).coeff 0 =
          (M.Dt (M.Dt (M.qM ⟨i.1, by omega⟩))).coeff 0 + (4 : κ)⁻¹ * (M.Dt (M.Dt WM)).coeff 0 := by
        rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
      have hc := (congrArg (fun f : LaurentSeries κ => f.coeff 0) h).trans hrhs
      rw [hcoeff (uM i), hcoeff WM] at hc
      dsimp only [Y2]
      linear_combination hc
    have h0 := huM_c4_rel 0; have h1 := huM_c4_rel 1; have h2 := huM_c4_rel 2
    change 2 * Y2 0 = (M.Dt (M.Dt (M.qM 0))).coeff 0 + (2 : κ)⁻¹ * WM.coeff 4 at h0
    change 2 * Y2 1 = (M.Dt (M.Dt (M.qM 1))).coeff 0 + (2 : κ)⁻¹ * WM.coeff 4 at h1
    change 2 * Y2 2 = (M.Dt (M.Dt (M.qM 2))).coeff 0 + (2 : κ)⁻¹ * WM.coeff 4 at h2
    rw [hNM0] at h0; rw [hNM1] at h1; rw [hNM2] at h2
    have hdY01 : M.ntY1 = Y0 1 - Y0 0 := by
      dsimp only [Y0, ntY1]; rw [← HahnSeries.coeff_sub, huM_diff01]
    have hdY12 : M.ntY2 = Y0 2 - Y0 1 := by
      dsimp only [Y0, ntY2]; rw [← HahnSeries.coeff_sub, huM_diff12]
    have hdY20 : M.ntY3 = Y0 0 - Y0 2 := by
      dsimp only [Y0, ntY3]; rw [← HahnSeries.coeff_sub, huM_diff20]
    simp only [hdY01, hdY12, hdY20, hY0_vec] at h0 h1 h2
    dsimp only [Ξ]
    linear_combination
      (2 : κ)⁻¹ * (X0 0 * h0 + X0 1 * h1 + X0 2 * h2) +
      ((4 : κ)⁻¹ * WM.coeff 4) * hX0_sum +
      (24 * k0 ^ 2 * γ) * hX0_sq_sum -
      (8 * k0 ^ 2 * γ * (X0 0 + X0 1 + X0 2)) * hX0_sum
  -- 10. `[z^4] I = 0` (`A_pair = U_κ - L_κ^2`) and `[z^1] U = 0` (`A_pair = (7/2) * b * Ξ`):
  let A_pair : κ := Y0 0 * X2 0 + Y0 1 * X2 1 + Y0 2 * X2 2
  have hab_κ3 : a * b * ((κ_ext 0) ^ 3 + (κ_ext 1) ^ 3 + (κ_ext 2) ^ 3) = U_κ + b * Ξ := by
    dsimp only [Ξ]
    rw [hU_c0]
    linear_combination
      (κ_ext 0) * (hκ_ext_sq 0) + (κ_ext 1) * (hκ_ext_sq 1) + (κ_ext 2) * (hκ_ext_sq 2)
  have hA_from_I4 : A_pair = U_κ - L_κ ^ 2 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 4) hinertia_split
    have h1_c4 : (1 : LaurentSeries κ).coeff 4 = 0 := by
      rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (by omega)]
    rw [h1_c4, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hc
    have hu4 : ∀ i : Fin 3, (uP i * uM i).coeff 4 =
        X0 i * Y2 i + (12 * k0 * X0 i) * (-4 * k0 * Y0 i) + X2 i * Y0 i := fun i => by
      have hm := coeff_mul_of_orderTop_ge (huP_ge0 i) (huM_ge2 i) 2
      simp only [Nat.cast_ofNat, show (0 + 2 + 2 : ℤ) = 4 by omega,
        Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_zero, Nat.cast_one, zero_add, tsub_zero,
        Nat.reduceSub, show (2 + 2 : ℤ) = 4 by omega, show (2 + 1 : ℤ) = 3 by omega,
        hX1_vec i, hY1_vec i] at hm
      rw [hm]; dsimp only [X0, Y0, X2, Y2]; ring
    have hw4 := coeff_mul_of_orderTop_ge hWP_ge0 hWM_ge0 4
    simp only [Nat.cast_ofNat, zero_add, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.cast_zero, Nat.cast_one, tsub_zero, Nat.reduceSub,
      hWP_c1, hWP_c3, hWM_c1, hWM_c3, mul_zero, zero_mul, add_zero] at hw4
    rw [hu4 0, hu4 1, hu4 2, hw4] at hc
    dsimp only [a, b, VP, VM] at hWP_c4 hWM_c4 hVP_VM hab_κ3 hX0Y2_pair hc
    rw [hWP_c4, hWM_c4] at hc
    dsimp only [A_pair, Ξ] at hab_κ3 hX0Y2_pair ⊢
    linear_combination hc - hX0Y2_pair + (48 * k0 ^ 2) * hXY0_sum - hVP_VM + hab_κ3
  have hA_from_U1 : A_pair = (7 : κ) * (2 : κ)⁻¹ * b * Ξ := by
    have hr_ext_c1 : ∀ i : Fin 3, (M.r (extE i)).coeff 1 = 6 * k0 * b * X0 i * (κ_ext i) ^ 3 := by
      intro i
      have hZ_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.ZL (extE i)).orderTop := by
        rw [hZL_ext i]
        simpa using orderTop_mul_ge (orderTop_sub_ge hWP_ge0 (huP_ge0 i))
          (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i)))
      have hr2_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r (extE i)) ^ 2).orderTop := by
        rw [sq]; simpa using orderTop_mul_ge (hr_ext_ge i) (hr_ext_ge i)
      have hZr1 := congrArg (fun f : LaurentSeries κ => f.coeff 1) (M.hZr_inv (extE i))
      have h1_c1 : (1 : LaurentSeries κ).coeff 1 = 0 := by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne (by omega)]
      have hm_zr := coeff_mul_of_orderTop_ge hZ_ge hr2_ge 1
      simp only [Nat.cast_one, zero_add, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_zero, tsub_self, Nat.reduceSub] at hm_zr
      change (M.ZL (extE i) * (M.r (extE i)) ^ 2).coeff 1 = (1 : LaurentSeries κ).coeff 1 at hZr1
      rw [h1_c1, hm_zr] at hZr1
      have hZ_c0 : (M.ZL (extE i)).coeff 0 = (a - X0 i) * b := by
        rw [hZL_ext i]
        have hm := coeff_mul_of_orderTop_ge (orderTop_sub_ge hWP_ge0 (huP_ge0 i))
          (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i))) 0
        simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
        rw [hm]; simp [a, b, X0, huM_c0 i]
      have hZ_c1 : (M.ZL (extE i)).coeff 1 = -12 * k0 * b * X0 i := by
        rw [hZL_ext i]
        have hm := coeff_mul_of_orderTop_ge (orderTop_sub_ge hWP_ge0 (huP_ge0 i))
          (orderTop_sub_ge hWM_ge0 ((WithTop.coe_le_coe.mpr (by omega)).trans (huM_ge2 i))) 1
        simp only [Nat.cast_one, zero_add, Finset.sum_range_succ, Finset.sum_range_one,
          Nat.cast_zero, tsub_self, Nat.reduceSub] at hm
        rw [hm]
        simp [a, b, X0, hWP_c1, hWM_c1, huM_c0 i, huM_c1 i, hX1_vec i]
        ring
      have hr2_c0 : ((M.r (extE i)) ^ 2).coeff 0 = (κ_ext i) ^ 2 := by
        rw [sq]
        have hm := coeff_mul_of_orderTop_ge (hr_ext_ge i) (hr_ext_ge i) 0
        simp only [Nat.cast_zero, Nat.zero_add, add_zero, Finset.sum_range_one, tsub_zero] at hm
        rw [hm]; simp [κ_ext, sq]
      have hr2_c1 : ((M.r (extE i)) ^ 2).coeff 1 = 2 * κ_ext i * (M.r (extE i)).coeff 1 := by
        rw [sq]
        have hm := coeff_mul_of_orderTop_ge (hr_ext_ge i) (hr_ext_ge i) 1
        simp only [Nat.cast_one, zero_add, Finset.sum_range_succ, Finset.sum_range_one,
          Nat.cast_zero, tsub_self, Nat.reduceSub] at hm
        rw [hm]; simp [κ_ext]; ring
      rw [hZ_c0, hZ_c1, hr2_c0, hr2_c1] at hZr1
      linear_combination
        ((2 : κ)⁻¹ * κ_ext i) * hZr1 - ((M.r (extE i)).coeff 1) * (hκ_ext_sq i)
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff 1) M.hr_sum
    rw [Fin.sum_univ_six] at hc
    have h1_c1 : (HahnSeries.C U_κ : LaurentSeries κ).coeff 1 = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    change (M.r 0 + M.r 1 + M.r 2 + M.r 3 + M.r 4 + M.r 5).coeff 1 =
      (HahnSeries.C U_κ).coeff 1 at hc
    have hr2_c1 := hr_ext_c1 0; have hr4_c1 := hr_ext_c1 1; have hr5_c1 := hr_ext_c1 2
    simp only [hext0, hext1, hext2] at hr2_c1 hr4_c1 hr5_c1
    simp only [HahnSeries.coeff_add, h1_c1, hr0_c1, hr3_c1, hr1_c1, hr2_c1, hr4_c1, hr5_c1] at hc
    simp only [HahnSeries.coeff_sub] at hc
    change M.ntZ1 * (-((2 : κ)⁻¹) *
        (((X2 1 - X2 0) * (Y0 1 - Y0 0) + (X0 1 - X0 0) * (Y2 1 - Y2 0)) * M.ntZ1 ^ 2 - 48 * k0 ^ 2) +
        24 * k0 ^ 2) +
      M.ntZ3 * (-((2 : κ)⁻¹) *
        (((X2 0 - X2 2) * (Y0 0 - Y0 2) + (X0 0 - X0 2) * (Y2 0 - Y2 2)) * M.ntZ3 ^ 2 - 48 * k0 ^ 2) +
        24 * k0 ^ 2) +
      6 * k0 * b * X0 0 * (κ_ext 0) ^ 3 +
      M.ntZ2 * (-((2 : κ)⁻¹) *
        (((X2 2 - X2 1) * (Y0 2 - Y0 1) + (X0 2 - X0 1) * (Y2 2 - Y2 1)) * M.ntZ2 ^ 2 - 48 * k0 ^ 2) +
        24 * k0 ^ 2) +
      6 * k0 * b * X0 1 * (κ_ext 1) ^ 3 +
      6 * k0 * b * X0 2 * (κ_ext 2) ^ 3 = 0 at hc
    rw [show M.ntZ1 * (-((2 : κ)⁻¹) *
          (((X2 1 - X2 0) * (Y0 1 - Y0 0) + (X0 1 - X0 0) * (Y2 1 - Y2 0)) * M.ntZ1 ^ 2 - 48 * k0 ^ 2) +
          24 * k0 ^ 2) =
        -((2 : κ)⁻¹) * M.ntZ1 ^ 3 * ((X2 1 - X2 0) * (Y0 1 - Y0 0) + (X0 1 - X0 0) * (Y2 1 - Y2 0)) +
          48 * k0 ^ 2 * M.ntZ1 by ring,
        show M.ntZ3 * (-((2 : κ)⁻¹) *
          (((X2 0 - X2 2) * (Y0 0 - Y0 2) + (X0 0 - X0 2) * (Y2 0 - Y2 2)) * M.ntZ3 ^ 2 - 48 * k0 ^ 2) +
          24 * k0 ^ 2) =
        -((2 : κ)⁻¹) * M.ntZ3 ^ 3 * ((X2 0 - X2 2) * (Y0 0 - Y0 2) + (X0 0 - X0 2) * (Y2 0 - Y2 2)) +
          48 * k0 ^ 2 * M.ntZ3 by ring,
        show M.ntZ2 * (-((2 : κ)⁻¹) *
          (((X2 2 - X2 1) * (Y0 2 - Y0 1) + (X0 2 - X0 1) * (Y2 2 - Y2 1)) * M.ntZ2 ^ 2 - 48 * k0 ^ 2) +
          24 * k0 ^ 2) =
        -((2 : κ)⁻¹) * M.ntZ2 ^ 3 * ((X2 2 - X2 1) * (Y0 2 - Y0 1) + (X0 2 - X0 1) * (Y2 2 - Y2 1)) +
          48 * k0 ^ 2 * M.ntZ2 by ring,
        hk_all.1, hk_all.2.1, hk_all.2.2] at hc
    have hmul_k0 : k0 * (A_pair - (7 : κ) * (2 : κ)⁻¹ * b * Ξ) = 0 := by
      dsimp only [A_pair, Ξ] at hX0Y2_pair ⊢
      linear_combination
        -((2 : κ) * (3 : κ)⁻¹) * hc +
        (32 * k0 ^ 2) * hz_sum +
        ((3 : κ)⁻¹ * k0 * (Y0 0 + Y0 1 + Y0 2)) * hX2_sum +
        ((3 : κ)⁻¹ * k0 * (Y2 0 + Y2 1 + Y2 2)) * hX0_sum -
        k0 * hX0Y2_pair
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_k0).resolve_left hk0_ne)
  -- 11. Construct `(ω_x, u, z_u, lam)` and apply `no_cubic_root_over_alg_C`:
  have hbΞ : b * Ξ = (2 : κ) * (7 : κ)⁻¹ * (U_κ - L_κ ^ 2) := by
    have h : (7 : κ) * (2 : κ)⁻¹ * (b * Ξ) = U_κ - L_κ ^ 2 := by
      linear_combination hA_from_I4 - hA_from_U1
    linear_combination (2 : κ) * (7 : κ)⁻¹ * h
  let u : κ := a * (X0 0)⁻¹
  have hu_ne : u ≠ 0 := mul_ne_zero ha_ne (inv_ne_zero hX0_vec.2.2)
  let z_u : κ := u⁻¹
  have hzu : z_u * u = 1 := inv_mul_cancel₀ hu_ne
  obtain ⟨s_ab, hs_ab⟩ := IsAlgClosed.isSquare (a * b)
  have hs_ab_sq : s_ab ^ 2 = a * b := by rw [sq, ← hs_ab]
  have hs_ab_43 : s_ab ^ 2 = (4 : κ) * (3 : κ)⁻¹ := by
    linear_combination hs_ab_sq + (4 : κ) * (3 : κ)⁻¹ * hab
  let lam : Fin 3 → κ := fun i => s_ab * κ_ext i
  have hlam_eq : ∀ i : Fin 3, (lam i) ^ 2 * (u - ω_x ^ (i : ℕ)) = u := by
    have hX0_pow : ∀ i : Fin 3, X0 i = ω_x ^ (i : ℕ) * X0 0 := by
      intro i; fin_cases i
      · dsimp only; rw [pow_zero, one_mul]; rfl
      · dsimp only; rw [pow_one]; exact hX0_vec.1
      · dsimp only; exact hX0_vec.2.1
    intro i
    dsimp only [lam, u]
    have hX_inv : X0 0 * (X0 0)⁻¹ = 1 := mul_inv_cancel₀ hX0_vec.2.2
    have hki := hκ_ext_sq i
    rw [hX0_pow i] at hki
    linear_combination
      (κ_ext i ^ 2 * (a * (X0 0)⁻¹ - ω_x ^ (i : ℕ))) * hs_ab_sq +
      (a * (X0 0)⁻¹) * hki +
      (a * b * κ_ext i ^ 2 * ω_x ^ (i : ℕ)) * hX_inv
  have hK_eq : (3 : κ) * (4 : κ)⁻¹ * (∑ i : Fin 3, lam i) ^ 2 =
      algebraMap ℂ κ ((M.U0 ^ 2 : ℝ) : ℂ) := by
    rw [Fin.sum_univ_three]
    dsimp only [lam]
    have hU_sq : U_κ ^ 2 = algebraMap ℂ κ ((M.U0 ^ 2 : ℝ) : ℂ) := by
      dsimp only [U_κ]; rw [Complex.ofReal_pow, map_pow]
    rw [← hU_sq, hU_c0]
    linear_combination ((3 : κ) * (4 : κ)⁻¹ * (κ_ext 0 + κ_ext 1 + κ_ext 2) ^ 2) * hs_ab_43
  have hrat_eq : (∑ i : Fin 3, (lam i) ^ 3) =
      algebraMap ℂ κ (((1 + (2 / 7 : ℝ) * (1 - M.L0 ^ 2 / M.U0) : ℝ) : ℂ)) *
        (∑ i : Fin 3, lam i) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [lam]
    have hU0_pos : 0 < M.U0 := by nlinarith [M.hUL_pos, sq_nonneg M.L0]
    have hmap_rat :
        algebraMap ℂ κ (((1 + (2 / 7 : ℝ) * (1 - M.L0 ^ 2 / M.U0) : ℝ) : ℂ)) * U_κ =
          U_κ + (2 : κ) * (7 : κ)⁻¹ * (U_κ - L_κ ^ 2) := by
      dsimp only [U_κ, L_κ]
      have hreal : ((1 + (2 / 7 : ℝ) * (1 - M.L0 ^ 2 / M.U0)) * M.U0 : ℝ) =
          M.U0 + (2 / 7 : ℝ) * (M.U0 - M.L0 ^ 2) := by
        field_simp [hU0_pos.ne'] <;> ring
      let f := (algebraMap ℂ κ).comp Complex.ofRealHom
      change f (1 + 2 / 7 * (1 - M.L0 ^ 2 / M.U0)) * f M.U0 =
        f M.U0 + 2 * 7⁻¹ * (f M.U0 - (f M.L0)^2)
      rw [← map_mul, hreal, map_add, map_mul, map_div₀, map_sub, map_pow, map_ofNat f 2, map_ofNat f 7, div_eq_mul_inv]
    have hsum_lam3 : (s_ab * κ_ext 0) ^ 3 + (s_ab * κ_ext 1) ^ 3 + (s_ab * κ_ext 2) ^ 3 =
        s_ab * (U_κ + b * Ξ) := by
      linear_combination
        (s_ab * ((κ_ext 0) ^ 3 + (κ_ext 1) ^ 3 + (κ_ext 2) ^ 3)) * hs_ab_sq +
        s_ab * hab_κ3
    rw [hsum_lam3, hbΞ, ← hmap_rat, hU_c0]
    ring
  exact no_cubic_root_over_alg_C M.hU0_sq M.hUL_pos hωx_eq hzu hlam_eq hK_eq hrat_eq

/-- **Master Nontrue Triangle Profile Reduction (`saari_equal_mass.tex:4294–4310, 4498–4510`):**
Every Branch B (`m_t = 2`) order-`1/2` nontrue triangle reduces (`0 sorry`) to either:
1. **Golden-Ratio Collinear-Column Profile (`W = 0`):** after an even cyclic shift on `{0, 1, 2}`
   fixing body `3` (preserving `U0, L0, IsNormalizedTime, m_t = 2` and `IsNontrueTriangle`),
   there exists `α : κ` with `α ^ 2 - α - 1 = 0`, `(z₁, z₂, z₃) = z₃ * (-1 - α, α, 1)`, and
   `y₁ * x₂ - x₁ * y₂ = 0`; or
2. **Independent Degree-`12` Profile (`W ≠ 0`):** in `M` itself, there exists `α : κ` with
   `((1 + α + α ^ 2) ^ 3 - 4 * α ^ 2 * (1 + α) ^ 2) ^ 2 - 7 * α ^ 4 * (1 + α) ^ 4 = 0`,
   `(z₁, z₂, z₃) = z₁ * (1, α, -1 - α)`, distinct cubes `k₁, k₂, k₃`, and
   `yᵢ = cy * kᵢ * (kⱼ - k_ℓ)` (`cy ≠ 0`). -/
theorem IsNontrueTriangle.golden_or_indep_profile [IsAlgClosed κ]
    {M : FiniteInertialLaurentModel κ} (hM : M.IsNontrueTriangle) :
    (∃ (M1 : FiniteInertialLaurentModel κ) (α : κ),
      M1.IsNontrueTriangle ∧
      M1.U0 = M.U0 ∧
      M1.L0 = M.L0 ∧
      α ^ 2 - α - 1 = 0 ∧
      M1.ntZ1 = (-1 - α) * M1.ntZ3 ∧
      M1.ntZ2 = α * M1.ntZ3 ∧
      M1.ntY1 * M1.ntX2 - M1.ntX1 * M1.ntY2 = 0) ∨
    (∃ α : κ,
      ((1 + α + α ^ 2) ^ 3 - 4 * α ^ 2 * (1 + α) ^ 2) ^ 2 - 7 * α ^ 4 * (1 + α) ^ 4 = 0 ∧
      M.ntZ2 = α * M.ntZ1 ∧
      M.ntZ3 = (-1 - α) * M.ntZ1 ∧
      M.ntY1 * M.ntX2 - M.ntX1 * M.ntY2 ≠ 0 ∧
      M.ntZ2 ^ 3 - M.ntZ3 ^ 3 ≠ 0 ∧
      M.ntZ3 ^ 3 - M.ntZ1 ^ 3 ≠ 0 ∧
      M.ntZ1 ^ 3 - M.ntZ2 ^ 3 ≠ 0 ∧
      (∃ cy : κ, cy ≠ 0 ∧
        M.ntY1 = cy * M.ntZ1 ^ 3 * (M.ntZ2 ^ 3 - M.ntZ3 ^ 3) ∧
        M.ntY2 = cy * M.ntZ2 ^ 3 * (M.ntZ3 ^ 3 - M.ntZ1 ^ 3) ∧
        M.ntY3 = cy * M.ntZ3 ^ 3 * (M.ntZ1 ^ 3 - M.ntZ2 ^ 3))) := by
  obtain ⟨hx_sum, hy_sum, hz_sum, _⟩ := hM.leading_relations
  obtain ⟨_, _, _, _, _, _, hz1_ne, hz2_ne, hz3_ne⟩ := hM.leading_nonzero
  rcases hM.profile_trichotomy with hq0 | ⟨hW0, hq3⟩ | ⟨hWne, hk23, hk31, hk12, hcy, hq6⟩
  · exact False.elim (hM.qProf_ne_zero hq0)
  · -- Golden-Ratio Collinear-Column Profile (`W = 0`, `q^3 + 8 s^2 = 0`):
    let A : κ := M.ntZ2 * (M.ntZ1)⁻¹
    have hz2_A : M.ntZ2 = A * M.ntZ1 := by dsimp [A]; rw [inv_mul_cancel_right₀ hz1_ne]
    have hz3_A : M.ntZ3 = (-1 - A) * M.ntZ1 := by
      have h3 : M.ntZ3 = -M.ntZ1 - M.ntZ2 := by linear_combination hz_sum
      rw [h3, hz2_A]; ring
    have hfac : M.ntZ1 ^ 6 * ((A ^ 2 - A - 1) * (A ^ 2 + A - 1) * (A ^ 2 + 3 * A + 1)) = 0 := by
      rw [hz2_A, hz3_A] at hq3
      linear_combination -hq3
    have h3fac := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 6 hz1_ne)
    -- Helper turning `A1^2 - A1 - 1 = 0` on any `M1` with `W1 = 0` into `α := 1 - A1`:
    have hmk_gold : ∀ (M1 : FiniteInertialLaurentModel κ) (hM1 : M1.IsNontrueTriangle),
        M1.U0 = M.U0 → M1.L0 = M.L0 →
        M1.ntY1 * M1.ntX2 - M1.ntX1 * M1.ntY2 = 0 →
        (M1.ntZ2 * (M1.ntZ1)⁻¹) ^ 2 - (M1.ntZ2 * (M1.ntZ1)⁻¹) - 1 = 0 →
        ∃ (M' : FiniteInertialLaurentModel κ) (α : κ),
          M'.IsNontrueTriangle ∧ M'.U0 = M.U0 ∧ M'.L0 = M.L0 ∧
          α ^ 2 - α - 1 = 0 ∧ M'.ntZ1 = (-1 - α) * M'.ntZ3 ∧ M'.ntZ2 = α * M'.ntZ3 ∧
          M'.ntY1 * M'.ntX2 - M'.ntX1 * M'.ntY2 = 0 := by
      intro M1 hM1 hU1 hL1 hW1 hA1
      obtain ⟨_, _, hz1_sum, _⟩ := hM1.leading_relations
      obtain ⟨_, _, _, _, _, _, hz11_ne, _, _⟩ := hM1.leading_nonzero
      let A1 := M1.ntZ2 * (M1.ntZ1)⁻¹
      have hz2_1 : M1.ntZ2 = A1 * M1.ntZ1 := by dsimp only [A1]; rw [inv_mul_cancel_right₀ hz11_ne]
      have hz3_1 : M1.ntZ3 = (-1 - A1) * M1.ntZ1 := by
        have h3 : M1.ntZ3 = -M1.ntZ1 - M1.ntZ2 := by linear_combination hz1_sum
        rw [h3, hz2_1]; ring
      let α : κ := 1 - A1
      refine ⟨M1, α, hM1, hU1, hL1, ?_, ?_, ?_, hW1⟩
      · dsimp only [α, A1]; linear_combination hA1
      · rw [hz3_1]; dsimp only [α, A1]; linear_combination (M1.ntZ1) * hA1
      · rw [hz2_1, hz3_1]; dsimp only [α, A1]; linear_combination (-M1.ntZ1) * hA1
    have hW_012 : (M.perm permCyc012).ntY1 * (M.perm permCyc012).ntX2 -
        (M.perm permCyc012).ntX1 * (M.perm permCyc012).ntY2 = 0 := by
      rw [(M.ntX_perm_cyc012).1, (M.ntX_perm_cyc012).2.1,
          (M.ntY_perm_cyc012).1, (M.ntY_perm_cyc012).2.1]
      linear_combination hW0 + M.ntY2 * hx_sum - M.ntX2 * hy_sum
    have hW_021 : (M.perm permCyc021).ntY1 * (M.perm permCyc021).ntX2 -
        (M.perm permCyc021).ntX1 * (M.perm permCyc021).ntY2 = 0 := by
      rw [(M.ntX_perm_cyc021).1, (M.ntX_perm_cyc021).2.1,
          (M.ntY_perm_cyc021).1, (M.ntY_perm_cyc021).2.1]
      linear_combination hW0 - M.ntY1 * hx_sum + M.ntX1 * hy_sum
    rcases mul_eq_zero.mp h3fac with h12 | h3_0
    · rcases mul_eq_zero.mp h12 with h1_0 | h2_0
      · exact Or.inl (hmk_gold M hM rfl rfl hW0 h1_0)
      · -- `A^2 + A - 1 = 0` → apply `permCyc021` (`A'' = z1 / z3 = -1 / (1 + A)`):
        refine Or.inl (hmk_gold (M.perm permCyc021) hM.perm_cyc021 rfl rfl hW_021 ?_)
        rw [(M.ntZ_perm_cyc021).1, (M.ntZ_perm_cyc021).2.1]
        have h1A_ne : -1 - A ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz3_A; exact hz3_ne hz3_A
        have hinv : M.ntZ3 * (M.ntZ3)⁻¹ = 1 := mul_inv_cancel₀ hz3_ne
        have hmul : (-1 - A) ^ 2 * ((M.ntZ1 * (M.ntZ3)⁻¹) ^ 2 - (M.ntZ1 * (M.ntZ3)⁻¹) - 1) = 0 := by
          have hz3' : (-1 - A) * (M.ntZ1 * (M.ntZ3)⁻¹) = 1 := by
            calc (-1 - A) * (M.ntZ1 * (M.ntZ3)⁻¹)
                = ((-1 - A) * M.ntZ1) * (M.ntZ3)⁻¹ := by ring
              _ = 1 := by rw [← hz3_A, hinv]
          linear_combination
            ((-1 - A) * (M.ntZ1 * (M.ntZ3)⁻¹) + 1 - (-1 - A)) * hz3' - h2_0
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 h1A_ne)
    · -- `A^2 + 3 * A + 1 = 0` → apply `permCyc012` (`A' = z3 / z2 = (-1 - A) / A`):
      refine Or.inl (hmk_gold (M.perm permCyc012) hM.perm_cyc012 rfl rfl hW_012 ?_)
      rw [(M.ntZ_perm_cyc012).1, (M.ntZ_perm_cyc012).2.1]
      have hA_ne : A ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz2_A; exact hz2_ne hz2_A
      have hinv : M.ntZ2 * (M.ntZ2)⁻¹ = 1 := mul_inv_cancel₀ hz2_ne
      have hmul : A ^ 2 * ((M.ntZ3 * (M.ntZ2)⁻¹) ^ 2 - (M.ntZ3 * (M.ntZ2)⁻¹) - 1) = 0 := by
        have hz2' : A * (M.ntZ1 * (M.ntZ2)⁻¹) = 1 := by
          calc A * (M.ntZ1 * (M.ntZ2)⁻¹) = (A * M.ntZ1) * (M.ntZ2)⁻¹ := by ring
            _ = 1 := by rw [← hz2_A, hinv]
        rw [hz3_A]
        linear_combination
          ((-1 - A) ^ 2 * A * (M.ntZ1 * (M.ntZ2)⁻¹) + (-1 - A) ^ 2 - (-1 - A) * A) * hz2' + h3_0
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hA_ne)
  · -- Independent Degree-12 Profile (`W ≠ 0`, `q^6 + 8 q^3 s^2 + 9 s^4 = 0`):
    let α : κ := M.ntZ2 * (M.ntZ1)⁻¹
    have hz2_α : M.ntZ2 = α * M.ntZ1 := by dsimp [α]; rw [inv_mul_cancel_right₀ hz1_ne]
    have hz3_α : M.ntZ3 = (-1 - α) * M.ntZ1 := by
      have h3 : M.ntZ3 = -M.ntZ1 - M.ntZ2 := by linear_combination hz_sum
      rw [h3, hz2_α]; ring
    have hP12 : M.ntZ1 ^ 12 *
        (((1 + α + α ^ 2) ^ 3 - 4 * α ^ 2 * (1 + α) ^ 2) ^ 2 - 7 * α ^ 4 * (1 + α) ^ 4) = 0 := by
      rw [hz2_α, hz3_α] at hq6
      linear_combination hq6
    exact Or.inr ⟨α, (mul_eq_zero.mp hP12).resolve_left (pow_ne_zero 12 hz1_ne),
      hz2_α, hz3_α, hWne, hk23, hk31, hk12, hcy⟩

end NontrueTriangleProfile

end FiniteInertialLaurentModel

end Saari.EqualMass
