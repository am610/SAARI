import Saari.EqualMassDimBound
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equal-Mass `d = 3` Base I: Haar Coordinates, Planar Square Potential Minimum, Rectangle Hit, Projective Nullstellensatz Elimination, & Rectangle Branch Reduction (`0 sorry`)

Shared base of the equal-mass dimension-three exclusion (`saari_equal_mass.tex` Section
`sec:d3-exclusion`), in `namespace Saari.EqualMass`, with `0 sorry` and `0` custom axioms:
1. **`unit_inertia_four_equal_U_ge_square` (`0 sorry`, zero external citations):**
   Elementary Haar-squared 3-point complex Fermat-Torricelli proof that for every centered
   collision-free unit-mass `Fin 4` configuration `z` with `momentOfInertiaC m4 z = 1`,
   `4 * Real.sqrt 2 + 2 ≤ potentialEnergyC 1 m4 z`, with equality forcing every squared mutual
   distance `distEdge z e ^ 2` to lie in `{1 / 2, 1}` (a square).
2. **`sqDistZariskiDim_le_zero_at_square_potential` (`0 sorry`):**
   Unconditionally rules out `sqDistZariskiDim a b z ∈ {1, 2, 3}` at the minimum potential level
   `U₀ = 4 * Real.sqrt 2 + 2` (`sqDistZariskiDim a b z ≤ 0`).
3. **`exists_nonsquare_unitRect_of_gt_square_potential` (`0 sorry`):**
   For every `U₀ > 4 * Real.sqrt 2 + 2`, constructs a collision-free centered unit-inertia
   nonsquare rectangle `unitRectConfig u_*` (`u_* ∈ Ioo 0 (Real.sqrt 2 - 1)`,
   `u_* ^ 2 + 2 * u_* - 1 < 0`) achieving `potentialEnergyC 1 m4 (unitRectConfig u_*) = U₀`.
4. **`projective_nullstellensatz_minor_elimination` (`0 sorry`, replaces `Proj` scheme properness):**
   Pure affine-Nullstellensatz + `C_A * R_A` matrix-determinant theorem proving that whenever
   homogeneous velocity polynomials `H₁, ..., Hₘ ∈ A[v₀, ..., v_{n-1}]` over any commutative
   `ℂ`-algebra `A` have only the trivial common zero `v = 0` at a specialization `ev_* : A →ₐ[ℂ] ℂ`,
   there exists `Δ ∈ A` with `ev_* Δ = 1 ≠ 0` such that `ev Δ = 0` at every specialization
   `ev : A →ₐ[ℂ] ℂ` admitting a nonzero projective solution `v ∈ ℂⁿ \ {0}`.
5. **`rect_linear_velocity_reduction` & `rect_fifth_deriv_branch_split` (`0 sorry`):**
   Exact complex velocity linear reduction (`I' = I''' = 0 → a = 0 ∧ d = 0`) and 5th-derivative
   branch factorization (`p = 0 ∨ q = 0 ∨ (1 - u²)³ b + (2 u)³ c = 0`) for every nonsquare
   rectangle `u ∈ (0, 1)`, `u² + 2 u - 1 ≠ 0`.
-/

namespace Saari.EqualMass

open scoped BigOperators
open Finset Set

/-! ## 1. Haar Coordinates & Pairwise Complex Reciprocal-Norm Inequality -/

noncomputable def haarU (z : Fin 4 → ℂ) : ℂ := (z 0 + z 1 - z 2 - z 3) / 2
noncomputable def haarV (z : Fin 4 → ℂ) : ℂ := (z 0 - z 1 + z 2 - z 3) / 2
noncomputable def haarC (z : Fin 4 → ℂ) : ℂ := (z 0 - z 1 - z 2 + z 3) / 2

lemma distEdge_haar (z : Fin 4 → ℂ) :
    distEdge z 0 = ‖haarV z + haarC z‖ ∧
    distEdge z 1 = ‖haarU z + haarC z‖ ∧
    distEdge z 2 = ‖haarU z + haarV z‖ ∧
    distEdge z 3 = ‖haarU z - haarV z‖ ∧
    distEdge z 4 = ‖haarU z - haarC z‖ ∧
    distEdge z 5 = ‖haarV z - haarC z‖ := by
  have h0 : z 1 - z 0 = -(haarV z + haarC z) := by unfold haarV haarC; ring
  have h1 : z 2 - z 0 = -(haarU z + haarC z) := by unfold haarU haarC; ring
  have h2 : z 3 - z 0 = -(haarU z + haarV z) := by unfold haarU haarV; ring
  have h3 : z 2 - z 1 = -(haarU z - haarV z) := by unfold haarU haarV; ring
  have h4 : z 3 - z 1 = -(haarU z - haarC z) := by unfold haarU haarC; ring
  have h5 : z 3 - z 2 = -(haarV z - haarC z) := by unfold haarV haarC; ring
  dsimp only [distEdge, sqDistPair, Matrix.cons_val]
  rw [h0, h1, h2, h3, h4, h5]
  simp only [norm_neg, and_self]

lemma unit4_haar_norm_sq_sum {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    ‖haarU z‖ ^ 2 + ‖haarV z‖ ^ 2 + ‖haarC z‖ ^ 2 = momentOfInertiaC m4 z := by
  have hz := unit4_center_sum_zero hc
  have hz0_re : (z 0).re = -(z 1).re - (z 2).re - (z 3).re := by
    have h := congrArg Complex.re hz; simp at h; linarith
  have hz0_im : (z 0).im = -(z 1).im - (z 2).im - (z 3).im := by
    have h := congrArg Complex.im hz; simp at h; linarith
  rw [unit4_inertia_eq hc]
  unfold haarU haarV haarC
  simp only [← dotC_self_eq_norm_sq, dotC]
  simp [hz0_re, hz0_im]
  ring

/-- Pairwise reciprocal-norm inequality in `ℂ`:
`(‖x + y‖)⁻¹ + (‖x - y‖)⁻¹ ≥ 2 / √‖x² - y²‖`, with equality forcing
`‖x + y‖² = ‖x‖² + ‖y‖² ∧ ‖x - y‖² = ‖x‖² + ‖y‖² ∧ ‖x² - y²‖ = ‖x‖² + ‖y‖²`. -/
lemma inv_norm_add_add_inv_norm_sub_ge {x y : ℂ}
    (hp : 0 < ‖x + y‖) (hm : 0 < ‖x - y‖) :
    2 / Real.sqrt ‖x ^ 2 - y ^ 2‖ ≤ (‖x + y‖)⁻¹ + (‖x - y‖)⁻¹ ∧
    ((‖x + y‖)⁻¹ + (‖x - y‖)⁻¹ = 2 / Real.sqrt ‖x ^ 2 - y ^ 2‖ →
      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
      ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
      ‖x ^ 2 - y ^ 2‖ = ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hprod : ‖x + y‖ * ‖x - y‖ = ‖x ^ 2 - y ^ 2‖ := by
    rw [← norm_mul]; congr 1; ring
  have hP_pos : 0 < ‖x ^ 2 - y ^ 2‖ := by rw [← hprod]; positivity
  have hP_le : ‖x ^ 2 - y ^ 2‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    calc ‖x ^ 2 - y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_sub_le _ _
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_pow, norm_pow]
  have hsum_sq : (‖x + y‖ + ‖x - y‖) ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖ := by
    calc (‖x + y‖ + ‖x - y‖) ^ 2
        = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) + 2 * (‖x + y‖ * ‖x - y‖) := by ring
      _ = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖ := by rw [hpar, hprod]
  have hlhs_eq : (‖x + y‖)⁻¹ + (‖x - y‖)⁻¹ = (‖x + y‖ + ‖x - y‖) / ‖x ^ 2 - y ^ 2‖ := by
    rw [← hprod]; field_simp [hp.ne', hm.ne']; ring
  have hsq_ge : (2 / Real.sqrt ‖x ^ 2 - y ^ 2‖) ^ 2 ≤
      ((‖x + y‖ + ‖x - y‖) / ‖x ^ 2 - y ^ 2‖) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hP_pos.le, hsum_sq]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hnum : 4 * ‖x ^ 2 - y ^ 2‖ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖ := by
      linarith
    have h1 : 4 / ‖x ^ 2 - y ^ 2‖ = (4 * ‖x ^ 2 - y ^ 2‖) / ‖x ^ 2 - y ^ 2‖ ^ 2 := by
      field_simp [hP_pos.ne']
    rw [h2sq, h1]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hrhs_nonneg : 0 ≤ 2 / Real.sqrt ‖x ^ 2 - y ^ 2‖ := by positivity
  have hlhs_nonneg : 0 ≤ (‖x + y‖ + ‖x - y‖) / ‖x ^ 2 - y ^ 2‖ := by positivity
  have hineq : 2 / Real.sqrt ‖x ^ 2 - y ^ 2‖ ≤ (‖x + y‖)⁻¹ + (‖x - y‖)⁻¹ := by
    rw [hlhs_eq]
    exact (sq_le_sq₀ hrhs_nonneg hlhs_nonneg).mp hsq_ge
  refine ⟨hineq, fun heq => ?_⟩
  rw [hlhs_eq] at heq
  have hsq_eq : (2 / Real.sqrt ‖x ^ 2 - y ^ 2‖) ^ 2 =
      ((‖x + y‖ + ‖x - y‖) / ‖x ^ 2 - y ^ 2‖) ^ 2 := by rw [heq]
  have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [div_pow, div_pow, h2sq, Real.sq_sqrt hP_pos.le, hsum_sq] at hsq_eq
  have hclr : 4 * ‖x ^ 2 - y ^ 2‖ = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖ := by
    have hne2 : (‖x ^ 2 - y ^ 2‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hP_pos.ne'
    have hmul := congrArg (fun t => t * ‖x ^ 2 - y ^ 2‖ ^ 2) hsq_eq
    have hL : 4 / ‖x ^ 2 - y ^ 2‖ * ‖x ^ 2 - y ^ 2‖ ^ 2 = 4 * ‖x ^ 2 - y ^ 2‖ := by
      field_simp [hP_pos.ne']
    have hR : (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖) / ‖x ^ 2 - y ^ 2‖ ^ 2 *
        ‖x ^ 2 - y ^ 2‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖ :=
      div_mul_cancel₀ _ hne2
    change 4 / ‖x ^ 2 - y ^ 2‖ * ‖x ^ 2 - y ^ 2‖ ^ 2 =
      (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * ‖x ^ 2 - y ^ 2‖) / ‖x ^ 2 - y ^ 2‖ ^ 2 *
        ‖x ^ 2 - y ^ 2‖ ^ 2 at hmul
    linarith
  have hP_eq : ‖x ^ 2 - y ^ 2‖ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by linarith
  have hprod_sq : ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by
    calc ‖x + y‖ ^ 2 * ‖x - y‖ ^ 2 = (‖x + y‖ * ‖x - y‖) ^ 2 := by ring
      _ = (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by rw [hprod, hP_eq]
  have hdiff_zero : (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) ^ 2 = 0 := by
    calc (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) ^ 2
        = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) ^ 2 - 4 * (‖x + y‖ ^ 2 * ‖x - y‖ ^ 2) := by ring
      _ = 0 := by rw [hpar, hprod_sq]; ring
  have heq_pm : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero)
  exact ⟨by linarith, by linarith, hP_eq⟩

/-! ## 2. Elementary 3-Point Fermat-Torricelli Inequality & Global Square Potential Minimum -/

private lemma lagrange_dotC_wedgeC (u v : ℂ) :
    (dotC u v) ^ 2 + (wedgeC u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]
  ring

private lemma abs_dotC_le_mul_norm (u v : ℂ) : |dotC u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : |dotC u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow, ← lagrange_dotC_wedgeC u v]
    linarith [sq_nonneg (wedgeC u v)]
  exact (sq_le_sq₀ (abs_nonneg (dotC u v)) (by positivity)).mp hsq

private lemma three_am_gm_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h_ord : ∀ {x y z : ℝ}, 0 ≤ x → x ≤ y → y ≤ z → 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    intro x y z hx hxy hyz
    let p := y - x
    let q := z - y
    have hp : 0 ≤ p := sub_nonneg.mpr hxy
    have hq : 0 ≤ q := sub_nonneg.mpr hyz
    have hy : y = x + p := by dsimp [p]; ring
    have hz : z = x + p + q := by dsimp [p, q]; ring
    rw [hy, hz]
    have hdiff : (x + (x + p) + (x + p + q)) ^ 3 - 27 * (x * (x + p) * (x + p + q)) =
        9 * x * p ^ 2 + 9 * x * p * q + 9 * x * q ^ 2 + (2 * p + q) ^ 3 := by ring
    have hpos : 0 ≤ 9 * x * p ^ 2 + 9 * x * p * q + 9 * x * q ^ 2 + (2 * p + q) ^ 3 := by
      positivity
    linarith
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact h_ord ha hab hbc
    · rcases le_total a c with hac | hca
      · have h := h_ord ha hac hcb; linarith
      · have h := h_ord hc hca hab; linarith
  · rcases le_total a c with hac | hca
    · have h := h_ord hb hba hac; linarith
    · rcases le_total b c with hbc | hcb
      · have h := h_ord hb hbc hca; linarith
      · have h := h_ord hc hcb hba; linarith

private lemma ordered_three_complex_case_obtuse {A B C : ℂ}
    (hd1_pos : 0 < ‖B - C‖) (hd2_pos : 0 < ‖A - C‖) (hd3_pos : 0 < ‖A - B‖)
    (hsum1 : ‖A‖ + ‖B‖ + ‖C‖ = 1)
    (hobt : dotC (A - C) (B - C) ≤ -(1 / 2 : ℝ) * (‖B - C‖ * ‖A - C‖)) :
    2 * Real.sqrt 2 + 1 ≤
      (Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖A - C‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ ∧
    ((Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖A - C‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ =
      2 * Real.sqrt 2 + 1 →
      ‖A‖ = 1 / 2 ∧ ‖B‖ = 1 / 2 ∧ ‖C‖ = 0 ∧
      ‖B - C‖ = 1 / 2 ∧ ‖A - C‖ = 1 / 2 ∧ ‖A - B‖ = 1) := by
  let d1 := ‖B - C‖
  let d2 := ‖A - C‖
  let d3 := ‖A - B‖
  let X := A - C
  let Y := B - C
  have hX : ‖X‖ = d2 := rfl
  have hY : ‖Y‖ = d1 := rfl
  have hXY : X - Y = A - B := by dsimp only [X, Y]; ring
  let e1 : ℂ := ((d2⁻¹ : ℝ) : ℂ) * X
  let e2 : ℂ := ((d1⁻¹ : ℝ) : ℂ) * Y
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd2_pos.le),
        hX, inv_mul_cancel₀ hd2_pos.ne']
  have he2_norm : ‖e2‖ = 1 := by
    dsimp only [e2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd1_pos.le),
        hY, inv_mul_cancel₀ hd1_pos.ne']
  have hdot_e12 : dotC e1 e2 ≤ -(1 / 2 : ℝ) := by
    have hmul : dotC e1 e2 = (d1 * d2)⁻¹ * dotC X Y := by
      dsimp only [e1, e2]; unfold dotC; simp; ring
    rw [hmul]
    have hinv_pos : 0 < (d1 * d2)⁻¹ := inv_pos.mpr (mul_pos hd1_pos hd2_pos)
    have h1 := mul_le_mul_of_nonneg_left hobt hinv_pos.le
    have h2 : (d1 * d2)⁻¹ * (-(1 / 2 : ℝ) * (d1 * d2)) = -(1 / 2 : ℝ) := by
      rw [show (d1 * d2)⁻¹ * (-(1 / 2 : ℝ) * (d1 * d2)) =
          -(1 / 2 : ℝ) * ((d1 * d2)⁻¹ * (d1 * d2)) by ring,
        inv_mul_cancel₀ (mul_ne_zero hd1_pos.ne' hd2_pos.ne'), mul_one]
    exact h1.trans_eq h2
  have he12_norm : ‖e1 + e2‖ ≤ 1 := by
    have hsq : ‖e1 + e2‖ ^ 2 ≤ 1 ^ 2 := by
      have h : ‖e1 + e2‖ ^ 2 = ‖e1‖ ^ 2 + ‖e2‖ ^ 2 + 2 * dotC e1 e2 := by
        simp only [← dotC_self_eq_norm_sq, dotC, Complex.add_re, Complex.add_im]; ring
      rw [h, he1_norm, he2_norm]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hd12_sum_eq : d2 + d1 = dotC A e1 + dotC B e2 - dotC C (e1 + e2) := by
    have hx : dotC X e1 = d2 := by
      dsimp only [e1]
      have h : dotC X (((d2⁻¹ : ℝ) : ℂ) * X) = d2⁻¹ * dotC X X := by
        unfold dotC; simp; ring
      rw [h, dotC_self_eq_norm_sq, hX]; field_simp [hd2_pos.ne']
    have hy : dotC Y e2 = d1 := by
      dsimp only [e2]
      have h : dotC Y (((d1⁻¹ : ℝ) : ℂ) * Y) = d1⁻¹ * dotC Y Y := by
        unfold dotC; simp; ring
      rw [h, dotC_self_eq_norm_sq, hY]; field_simp [hd1_pos.ne']
    have hlin : dotC X e1 + dotC Y e2 = dotC A e1 + dotC B e2 - dotC C (e1 + e2) := by
      dsimp only [X, Y]; unfold dotC; simp; ring
    linarith
  have hA_le : dotC A e1 ≤ ‖A‖ := by
    have h := (le_abs_self _).trans (abs_dotC_le_mul_norm A e1)
    rwa [he1_norm, mul_one] at h
  have hB_le : dotC B e2 ≤ ‖B‖ := by
    have h := (le_abs_self _).trans (abs_dotC_le_mul_norm B e2)
    rwa [he2_norm, mul_one] at h
  have hC_le : -dotC C (e1 + e2) ≤ ‖C‖ := by
    have h1 : -dotC C (e1 + e2) ≤ ‖C‖ * ‖e1 + e2‖ :=
      (neg_le_abs _).trans (abs_dotC_le_mul_norm C (e1 + e2))
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg C) he12_norm)
  have hd12_le : d1 + d2 ≤ 1 := by linarith
  have hd3_le : d3 ≤ d1 + d2 := by
    have h : ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le X Y
    rw [hXY] at h; dsimp only [d3, d2, d1] at h ⊢; linarith
  have hd3_le1 : d3 ≤ 1 := hd3_le.trans hd12_le
  let s1 := Real.sqrt d1
  let s2 := Real.sqrt d2
  let s3 := Real.sqrt d3
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hd1_pos
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hd2_pos
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr hd3_pos
  have hs1_sq : s1 ^ 2 = d1 := Real.sq_sqrt hd1_pos.le
  have hs2_sq : s2 ^ 2 = d2 := Real.sq_sqrt hd2_pos.le
  have hs3_sq : s3 ^ 2 = d3 := Real.sq_sqrt hd3_pos.le
  have hs3_le1 : s3 ≤ 1 :=
    (sq_le_sq₀ hs3_pos.le zero_le_one).mp (by rw [hs3_sq, one_pow]; exact hd3_le1)
  have hs3_inv_ge : 1 ≤ s3⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one hs3_pos]; simpa using hs3_le1
  have hs12_le_sqrt2 : s1 + s2 ≤ Real.sqrt 2 := by
    have hsq2 : (s1 + s2) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have h : 2 * (s1 ^ 2 + s2 ^ 2) - (s1 + s2) ^ 2 = (s1 - s2) ^ 2 := by ring
      linarith [sq_nonneg (s1 - s2)]
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg 2)).mp hsq2
  have hs12_prod_ge4 : 4 ≤ (s1⁻¹ + s2⁻¹) * (s1 + s2) := by
    have h : (s1⁻¹ + s2⁻¹) * (s1 + s2) - 4 = (s1 - s2) ^ 2 / (s1 * s2) := by
      field_simp [hs1_pos.ne', hs2_pos.ne']; ring
    have hnn : 0 ≤ (s1 - s2) ^ 2 / (s1 * s2) := by positivity
    linarith
  have hsr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsr2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs12_inv_ge : 2 * Real.sqrt 2 ≤ s1⁻¹ + s2⁻¹ := by
    have h1 : 4 ≤ (s1⁻¹ + s2⁻¹) * Real.sqrt 2 :=
      hs12_prod_ge4.trans (mul_le_mul_of_nonneg_left hs12_le_sqrt2 (by positivity))
    have h2 : (2 * Real.sqrt 2) * Real.sqrt 2 ≤ (s1⁻¹ + s2⁻¹) * Real.sqrt 2 := by
      rw [mul_assoc, hsr2_sq]; linarith
    exact le_of_mul_le_mul_right h2 hsr2_pos
  refine ⟨by change 2 * Real.sqrt 2 + 1 ≤ s1⁻¹ + s2⁻¹ + s3⁻¹; linarith, fun heq => ?_⟩
  change s1⁻¹ + s2⁻¹ + s3⁻¹ = 2 * Real.sqrt 2 + 1 at heq
  have hs3_inv_eq : s3⁻¹ = 1 := by linarith
  have hs12_inv_eq : s1⁻¹ + s2⁻¹ = 2 * Real.sqrt 2 := by linarith
  have hs3_eq1 : s3 = 1 := inv_eq_one.mp hs3_inv_eq
  have hd3_eq1 : d3 = 1 := by rw [← hs3_sq, hs3_eq1, one_pow]
  have hd12_eq1 : d1 + d2 = 1 := by linarith
  have hs12_eq_sqrt2 : s1 + s2 = Real.sqrt 2 := by
    have h2sr2_sq : (2 * Real.sqrt 2) * Real.sqrt 2 = 4 := by
      calc (2 * Real.sqrt 2) * Real.sqrt 2 = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 4 := by rw [hsr2_sq]; norm_num
    have hprod_le4 : (2 * Real.sqrt 2) * (s1 + s2) ≤ 4 := by
      have h := mul_le_mul_of_nonneg_left hs12_le_sqrt2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
      rwa [h2sr2_sq] at h
    rw [hs12_inv_eq] at hs12_prod_ge4
    have hprod_eq : (2 * Real.sqrt 2) * (s1 + s2) = (2 * Real.sqrt 2) * Real.sqrt 2 := by
      rw [h2sr2_sq]; linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsr2_pos.ne') hprod_eq
  have hs1_eq_s2 : s1 = s2 := by
    have h : (s1 + s2) ^ 2 = 2 := by rw [hs12_eq_sqrt2]; exact Real.sq_sqrt (by norm_num)
    have hdiff0 : (s1 - s2) ^ 2 = 0 := by
      calc (s1 - s2) ^ 2 = 2 * (s1 ^ 2 + s2 ^ 2) - (s1 + s2) ^ 2 := by ring
        _ = 2 * (d1 + d2) - 2 := by rw [hs1_sq, hs2_sq, h]
        _ = 0 := by rw [hd12_eq1]; norm_num
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
  have hd1_eq : d1 = 1 / 2 := by
    have : d1 = d2 := by rw [← hs1_sq, ← hs2_sq, hs1_eq_s2]
    linarith
  have hd2_eq2 : d2 = 1 / 2 := by linarith
  have hAB_le : d3 ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
  have hC0 : ‖C‖ = 0 := by linarith [norm_nonneg C]
  have hCz : C = 0 := norm_eq_zero.mp hC0
  have hB_half : ‖B‖ = 1 / 2 := by
    have : d1 = ‖B - C‖ := rfl
    rw [hCz, sub_zero] at this; linarith
  have hA_half : ‖A‖ = 1 / 2 := by
    have : d2 = ‖A - C‖ := rfl
    rw [hCz, sub_zero] at this; linarith
  exact ⟨hA_half, hB_half, hC0, hd1_eq, hd2_eq2, hd3_eq1⟩

private lemma ordered_three_complex_case_acute {A B C : ℂ}
    (hd1_pos : 0 < ‖B - C‖) (hd2_pos : 0 < ‖A - C‖) (hd3_pos : 0 < ‖A - B‖)
    (hsum1 : ‖A‖ + ‖B‖ + ‖C‖ = 1)
    (hlaw : ‖A - B‖ ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * dotC (A - C) (B - C))
    (hdot_lb : -(1 / 2 : ℝ) * (‖B - C‖ * ‖A - C‖) < dotC (A - C) (B - C))
    (hdot_ub : dotC (A - C) (B - C) ≤ (1 / 2 : ℝ) * (‖B - C‖ * ‖A - C‖)) :
    2 * Real.sqrt 2 + 1 <
      (Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖A - C‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ := by
  let d1 := ‖B - C‖
  let d2 := ‖A - C‖
  let d3 := ‖A - B‖
  let X := A - C
  let Y := B - C
  have hX : ‖X‖ = d2 := rfl
  have hY : ‖Y‖ = d1 := rfl
  have hdot_sq : (dotC X Y) ^ 2 ≤ (1 / 4 : ℝ) * (d1 ^ 2 * d2 ^ 2) := by
    have h1 : |dotC X Y| ≤ (1 / 2 : ℝ) * (d1 * d2) := abs_le.mpr ⟨by linarith, hdot_ub⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; linarith
  have hwedge_sq : (3 / 4 : ℝ) * (d1 ^ 2 * d2 ^ 2) ≤ (wedgeC X Y) ^ 2 := by
    have hlag := lagrange_dotC_wedgeC X Y
    rw [hX, hY] at hlag; linarith
  have harea_lb : (3 / 2 : ℝ) * (d1 * d2) ≤ Real.sqrt 3 * |wedgeC X Y| := by
    have hsq : ((3 / 2 : ℝ) * (d1 * d2)) ^ 2 ≤ (Real.sqrt 3 * |wedgeC X Y|) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hF2_le1 : (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) / 2 + Real.sqrt 3 * |wedgeC X Y| ≤ 1 := by
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    by_cases hw : 0 ≤ wedgeC X Y
    · let ζ : ℂ := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
      have hζ_norm : ‖ζ‖ = 1 := by
        have hsq : ‖ζ‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ζ]; rw [← dotC_self_eq_norm_sq, dotC]; simp
          ring_nf; rw [hs3_sq]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg ζ) zero_le_one).mp hsq
      have hζ1_norm : ‖ζ - 1‖ = 1 := by
        have hsq : ‖ζ - 1‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ζ]; rw [← dotC_self_eq_norm_sq, dotC]; simp
          ring_nf; rw [hs3_sq]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg (ζ - 1)) zero_le_one).mp hsq
      have htri : ‖X - ζ * Y‖ ≤ 1 := by
        have hid : X - ζ * Y = A - ζ * B + (ζ - 1) * C := by dsimp only [X, Y]; ring
        rw [hid]
        calc ‖A - ζ * B + (ζ - 1) * C‖
            ≤ ‖A - ζ * B‖ + ‖(ζ - 1) * C‖ := norm_add_le _ _
          _ ≤ (‖A‖ + ‖ζ * B‖) + ‖(ζ - 1) * C‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖A‖ + ‖B‖ + ‖C‖ := by
              rw [norm_mul, norm_mul, hζ_norm, hζ1_norm, one_mul, one_mul]
          _ = 1 := hsum1
      have htri_sq : ‖X - ζ * Y‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hexp : ‖X - ζ * Y‖ ^ 2 =
          (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) / 2 + Real.sqrt 3 * wedgeC X Y := by
        change ‖X - ζ * Y‖ ^ 2 = (‖Y‖ ^ 2 + ‖X‖ ^ 2 + ‖A - B‖ ^ 2) / 2 + Real.sqrt 3 * wedgeC X Y
        rw [hlaw]
        change ‖X - ζ * Y‖ ^ 2 = (‖Y‖ ^ 2 + ‖X‖ ^ 2 + (‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * dotC X Y)) / 2 +
          Real.sqrt 3 * wedgeC X Y
        dsimp only [ζ]
        simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]
        simp
        ring_nf; rw [hs3_sq]; ring
      rw [abs_of_nonneg hw, ← hexp]
      exact htri_sq
    · have hw_lt : wedgeC X Y < 0 := lt_of_not_ge hw
      let ζ : ℂ := (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
      have hζ_norm : ‖ζ‖ = 1 := by
        have hsq : ‖ζ‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ζ]; rw [← dotC_self_eq_norm_sq, dotC]; simp
          ring_nf; rw [hs3_sq]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg ζ) zero_le_one).mp hsq
      have hζ1_norm : ‖ζ - 1‖ = 1 := by
        have hsq : ‖ζ - 1‖ ^ 2 = 1 ^ 2 := by
          dsimp only [ζ]; rw [← dotC_self_eq_norm_sq, dotC]; simp
          ring_nf; rw [hs3_sq]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg (ζ - 1)) zero_le_one).mp hsq
      have htri : ‖X - ζ * Y‖ ≤ 1 := by
        have hid : X - ζ * Y = A - ζ * B + (ζ - 1) * C := by dsimp only [X, Y]; ring
        rw [hid]
        calc ‖A - ζ * B + (ζ - 1) * C‖
            ≤ ‖A - ζ * B‖ + ‖(ζ - 1) * C‖ := norm_add_le _ _
          _ ≤ (‖A‖ + ‖ζ * B‖) + ‖(ζ - 1) * C‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖A‖ + ‖B‖ + ‖C‖ := by
              rw [norm_mul, norm_mul, hζ_norm, hζ1_norm, one_mul, one_mul]
          _ = 1 := hsum1
      have htri_sq : ‖X - ζ * Y‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hexp : ‖X - ζ * Y‖ ^ 2 =
          (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) / 2 - Real.sqrt 3 * wedgeC X Y := by
        change ‖X - ζ * Y‖ ^ 2 = (‖Y‖ ^ 2 + ‖X‖ ^ 2 + ‖A - B‖ ^ 2) / 2 - Real.sqrt 3 * wedgeC X Y
        rw [hlaw]
        change ‖X - ζ * Y‖ ^ 2 = (‖Y‖ ^ 2 + ‖X‖ ^ 2 + (‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * dotC X Y)) / 2 -
          Real.sqrt 3 * wedgeC X Y
        dsimp only [ζ]
        simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]
        simp
        ring_nf; rw [hs3_sq]; ring
      rw [abs_of_neg hw_lt, mul_neg, ← sub_eq_add_neg, ← hexp]
      exact htri_sq
  have hlow_le1 : (5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2 ≤ 1 := by
    have h1 : (5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2 ≤
        (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) / 2 + (3 / 2 : ℝ) * (d1 * d2) := by
      have : ((d1 ^ 2 + d2 ^ 2 + d3 ^ 2) / 2 + (3 / 2 : ℝ) * (d1 * d2)) -
          ((5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2) = (d1 - d2) ^ 2 / 2 := by ring
      linarith [sq_nonneg (d1 - d2)]
    linarith
  have hprod_bound : (675 / 32 : ℝ) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 2) ≤ 1 := by
    have hcube : ((5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2) ^ 3 ≤ 1 := by
      have hnn : 0 ≤ (5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2 := by positivity
      have h := pow_le_pow_left₀ hnn hlow_le1 3
      norm_num at h; exact h
    have ham : (675 / 32 : ℝ) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 2) ≤
        ((5 / 2 : ℝ) * (d1 * d2) + (1 / 2 : ℝ) * d3 ^ 2) ^ 3 := by
      have h := three_am_gm_cube
        (by positivity : 0 ≤ (5 / 4 : ℝ) * (d1 * d2))
        (by positivity : 0 ≤ (5 / 4 : ℝ) * (d1 * d2))
        (by positivity : 0 ≤ (1 / 2 : ℝ) * d3 ^ 2)
      linarith
    exact ham.trans hcube
  let S_inv := (Real.sqrt d1)⁻¹ + (Real.sqrt d2)⁻¹ + (Real.sqrt d3)⁻¹
  have hS_pos : 0 < S_inv := by positivity
  have hS_cube : 27 * (Real.sqrt d1 * Real.sqrt d2 * Real.sqrt d3)⁻¹ ≤ S_inv ^ 3 := by
    have h := three_am_gm_cube
      (by positivity : 0 ≤ (Real.sqrt d1)⁻¹)
      (by positivity : 0 ≤ (Real.sqrt d2)⁻¹)
      (by positivity : 0 ≤ (Real.sqrt d3)⁻¹)
    have hinv_eq : (Real.sqrt d1 * Real.sqrt d2 * Real.sqrt d3)⁻¹ =
        (Real.sqrt d1)⁻¹ * (Real.sqrt d2)⁻¹ * (Real.sqrt d3)⁻¹ := by
      field_simp [(Real.sqrt_pos.mpr hd1_pos).ne', (Real.sqrt_pos.mpr hd2_pos).ne',
        (Real.sqrt_pos.mpr hd3_pos).ne']
    rw [hinv_eq]
    exact h
  have hS_12 : (358722675 / 32 : ℝ) ≤ S_inv ^ 12 := by
    have h4 := pow_le_pow_left₀ (by positivity) hS_cube 4
    have hpow12 : (S_inv ^ 3) ^ 4 = S_inv ^ 12 := by ring
    rw [hpow12] at h4
    have hrad4 : (Real.sqrt d1 * Real.sqrt d2 * Real.sqrt d3) ^ 4 =
        d1 ^ 2 * d2 ^ 2 * d3 ^ 2 := by
      calc (Real.sqrt d1 * Real.sqrt d2 * Real.sqrt d3) ^ 4
          = ((Real.sqrt d1) ^ 2) ^ 2 * ((Real.sqrt d2) ^ 2) ^ 2 * ((Real.sqrt d3) ^ 2) ^ 2 := by
            ring
        _ = d1 ^ 2 * d2 ^ 2 * d3 ^ 2 := by
            rw [Real.sq_sqrt hd1_pos.le, Real.sq_sqrt hd2_pos.le, Real.sq_sqrt hd3_pos.le]
    have hlhs4 : (27 * (Real.sqrt d1 * Real.sqrt d2 * Real.sqrt d3)⁻¹) ^ 4 =
        (27 ^ 4 : ℝ) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, hrad4]
    rw [hlhs4] at h4
    have hpos_p : 0 < d1 ^ 2 * d2 ^ 2 * d3 ^ 2 := by positivity
    have hinv_ge : (675 / 32 : ℝ) ≤ (d1 ^ 2 * d2 ^ 2 * d3 ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hpos_p]; linarith
    have hnum : (358722675 / 32 : ℝ) ≤ (27 ^ 4 : ℝ) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 2)⁻¹ := by
      calc (358722675 / 32 : ℝ) = (27 ^ 4 : ℝ) * (675 / 32) := by norm_num
        _ ≤ (27 ^ 4 : ℝ) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
    exact hnum.trans h4
  have htarget_12 : (2 * Real.sqrt 2 + 1) ^ 12 < (358722675 / 32 : ℝ) := by
    have hsqrt2_lt : Real.sqrt 2 < (99 / 70 : ℝ) := by
      have hsq : Real.sqrt 2 ^ 2 < (99 / 70 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      by_contra hge
      have hle : (99 / 70 : ℝ) ≤ Real.sqrt 2 := le_of_not_gt hge
      have hp := pow_le_pow_left₀ (by norm_num) hle 2
      linarith
    have hlin : 2 * Real.sqrt 2 + 1 < (134 / 35 : ℝ) := by linarith
    have hpow : (2 * Real.sqrt 2 + 1) ^ 12 < (134 / 35 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hlin (by positivity) (by decide)
    have hrat : (134 / 35 : ℝ) ^ 12 < (358722675 / 32 : ℝ) := by norm_num
    exact hpow.trans hrat
  by_contra hnot_lt
  have hle : S_inv ≤ 2 * Real.sqrt 2 + 1 := le_of_not_gt hnot_lt
  have hp := pow_le_pow_left₀ hS_pos.le hle 12
  linarith

private lemma ordered_three_complex_inv_sqrt_sub_ge {A B C : ℂ}
    (hd1_pos : 0 < ‖B - C‖) (hd2_pos : 0 < ‖C - A‖) (hd3_pos : 0 < ‖A - B‖)
    (hsum1 : ‖A‖ + ‖B‖ + ‖C‖ = 1)
    (hd13 : ‖B - C‖ ≤ ‖A - B‖) (hd23 : ‖C - A‖ ≤ ‖A - B‖) :
    2 * Real.sqrt 2 + 1 ≤
      (Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖C - A‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ ∧
    ((Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖C - A‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ =
      2 * Real.sqrt 2 + 1 →
      ‖A‖ = 1 / 2 ∧ ‖B‖ = 1 / 2 ∧ ‖C‖ = 0 ∧
      ‖B - C‖ = 1 / 2 ∧ ‖C - A‖ = 1 / 2 ∧ ‖A - B‖ = 1) := by
  have hd2_eq : ‖C - A‖ = ‖A - C‖ := norm_sub_rev C A
  rw [hd2_eq] at hd2_pos hd23 ⊢
  have hlaw : ‖A - B‖ ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * dotC (A - C) (B - C) := by
    have hXY : (A - C) - (B - C) = A - B := by ring
    have h : ‖(A - C) - (B - C)‖ ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * dotC (A - C) (B - C) := by
      simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]; ring
    rwa [hXY] at h
  have hdot_ub : dotC (A - C) (B - C) ≤ (1 / 2 : ℝ) * (‖B - C‖ * ‖A - C‖) := by
    rcases le_total ‖B - C‖ ‖A - C‖ with h12 | h21
    · have h23_sq : ‖A - C‖ ^ 2 ≤ ‖A - B‖ ^ 2 := pow_le_pow_left₀ hd2_pos.le hd23 2
      have h12_mul : ‖B - C‖ ^ 2 ≤ ‖B - C‖ * ‖A - C‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_left h12 hd1_pos.le
      linarith
    · have h13_sq : ‖B - C‖ ^ 2 ≤ ‖A - B‖ ^ 2 := pow_le_pow_left₀ hd1_pos.le hd13 2
      have h21_mul : ‖A - C‖ ^ 2 ≤ ‖B - C‖ * ‖A - C‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h21 hd2_pos.le
      linarith
  by_cases hobt : dotC (A - C) (B - C) ≤ -(1 / 2 : ℝ) * (‖B - C‖ * ‖A - C‖)
  · exact ordered_three_complex_case_obtuse hd1_pos hd2_pos hd3_pos hsum1 hobt
  · have hstrict := ordered_three_complex_case_acute hd1_pos hd2_pos hd3_pos hsum1 hlaw
      (lt_of_not_ge hobt) hdot_ub
    exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩

/-- Symmetric 3-point Fermat-Torricelli inequality in `ℂ`:
For pairwise distinct `A, B, C ∈ ℂ` with `‖A‖ + ‖B‖ + ‖C‖ = 1`,
`(√‖B - C‖)⁻¹ + (√‖C - A‖)⁻¹ + (√‖A - B‖)⁻¹ ≥ 2√2 + 1`, with equality forcing
`(‖B - C‖, ‖C - A‖, ‖A - B‖)` to be a permutation of `(1/2, 1/2, 1)` and `{‖A‖, ‖B‖, ‖C‖}`
to be `{1/2, 1/2, 0}`. -/
lemma three_complex_inv_sqrt_sub_ge {A B C : ℂ}
    (hd1_pos : 0 < ‖B - C‖) (hd2_pos : 0 < ‖C - A‖) (hd3_pos : 0 < ‖A - B‖)
    (hsum1 : ‖A‖ + ‖B‖ + ‖C‖ = 1) :
    2 * Real.sqrt 2 + 1 ≤
      (Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖C - A‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ ∧
    ((Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖C - A‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ =
      2 * Real.sqrt 2 + 1 →
      ((‖A‖ = 1 / 2 ∧ ‖B‖ = 1 / 2 ∧ ‖C‖ = 0 ∧
        ‖B - C‖ = 1 / 2 ∧ ‖C - A‖ = 1 / 2 ∧ ‖A - B‖ = 1) ∨
       (‖B‖ = 1 / 2 ∧ ‖C‖ = 1 / 2 ∧ ‖A‖ = 0 ∧
        ‖C - A‖ = 1 / 2 ∧ ‖A - B‖ = 1 / 2 ∧ ‖B - C‖ = 1) ∨
       (‖C‖ = 1 / 2 ∧ ‖A‖ = 1 / 2 ∧ ‖B‖ = 0 ∧
        ‖A - B‖ = 1 / 2 ∧ ‖B - C‖ = 1 / 2 ∧ ‖C - A‖ = 1))) := by
  by_cases h3max : ‖B - C‖ ≤ ‖A - B‖ ∧ ‖C - A‖ ≤ ‖A - B‖
  · obtain ⟨hineq, heq_imp⟩ :=
      ordered_three_complex_inv_sqrt_sub_ge hd1_pos hd2_pos hd3_pos hsum1 h3max.1 h3max.2
    exact ⟨hineq, fun h => Or.inl (heq_imp h)⟩
  · by_cases h1max : ‖C - A‖ ≤ ‖B - C‖ ∧ ‖A - B‖ ≤ ‖B - C‖
    · have hsum_perm : ‖B‖ + ‖C‖ + ‖A‖ = 1 := by linarith
      obtain ⟨hineq, heq_imp⟩ :=
        ordered_three_complex_inv_sqrt_sub_ge hd2_pos hd3_pos hd1_pos hsum_perm h1max.1 h1max.2
      refine ⟨by linarith, fun h => Or.inr (Or.inl (heq_imp (by linarith)))⟩
    · have h2max : ‖A - B‖ ≤ ‖C - A‖ ∧ ‖B - C‖ ≤ ‖C - A‖ := by
        rcases not_and_or.mp h3max with h | h <;> rcases not_and_or.mp h1max with k | k <;>
          exact ⟨by linarith, by linarith⟩
      have hsum_perm : ‖C‖ + ‖A‖ + ‖B‖ = 1 := by linarith
      obtain ⟨hineq, heq_imp⟩ :=
        ordered_three_complex_inv_sqrt_sub_ge hd3_pos hd1_pos hd2_pos hsum_perm h2max.1 h2max.2
      refine ⟨by linarith, fun h => Or.inr (Or.inr (heq_imp (by linarith)))⟩

/-- **Global Planar Unit-Inertia Potential Minimum Theorem (`4√2 + 2 ≤ U(z)`, `0 sorry`):**
Every centered collision-free unit-mass `Fin 4` configuration `z` with `momentOfInertiaC m4 z = 1`
satisfies `4 * √2 + 2 ≤ potentialEnergyC 1 m4 z`, and equality forces every squared mutual distance
`distEdge z e ^ 2` to lie in `{1 / 2, 1}` (the unit-inertia square!). -/
theorem unit_inertia_four_equal_U_ge_square {z : Fin 4 → ℂ}
    (hcoll : Function.Injective z) (hc : centerOfMassC m4 z = 0)
    (hI : momentOfInertiaC m4 z = 1) :
    4 * Real.sqrt 2 + 2 ≤ potentialEnergyC 1 m4 z ∧
    (potentialEnergyC 1 m4 z = 4 * Real.sqrt 2 + 2 →
      ∀ e : Fin 6, distEdge z e ^ 2 = 1 / 2 ∨ distEdge z e ^ 2 = 1) := by
  let u := haarU z
  let v := haarV z
  let c := haarC z
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := distEdge_haar z
  have hr_pos : ∀ e : Fin 6, 0 < distEdge z e := fun e =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hcoll.ne (sqDistPair_fst_ne_snd e).symm))
  have hvp_pos : 0 < ‖v + c‖ := by dsimp [v, c]; rw [← he0]; exact hr_pos 0
  have hvm_pos : 0 < ‖v - c‖ := by dsimp [v, c]; rw [← he5]; exact hr_pos 5
  have hup_pos : 0 < ‖u + c‖ := by dsimp [u, c]; rw [← he1]; exact hr_pos 1
  have hum_pos : 0 < ‖u - c‖ := by dsimp [u, c]; rw [← he4]; exact hr_pos 4
  have huvp_pos : 0 < ‖u + v‖ := by dsimp [u, v]; rw [← he2]; exact hr_pos 2
  have huvm_pos : 0 < ‖u - v‖ := by dsimp [u, v]; rw [← he3]; exact hr_pos 3
  obtain ⟨hvc_ge, hvc_eq⟩ := inv_norm_add_add_inv_norm_sub_ge hvp_pos hvm_pos
  obtain ⟨huc_ge, huc_eq⟩ := inv_norm_add_add_inv_norm_sub_ge hup_pos hum_pos
  obtain ⟨huv_ge, huv_eq⟩ := inv_norm_add_add_inv_norm_sub_ge huvp_pos huvm_pos
  let A := u ^ 2
  let B := v ^ 2
  let C := c ^ 2
  have hBC_pos : 0 < ‖B - C‖ := by
    dsimp [B, C]
    have : B - C = (v + c) * (v - c) := by dsimp [B, C]; ring
    rw [show v ^ 2 - c ^ 2 = (v + c) * (v - c) by ring, norm_mul]
    exact mul_pos hvp_pos hvm_pos
  have hCA_pos : 0 < ‖C - A‖ := by
    rw [norm_sub_rev]
    dsimp [A, C]
    rw [show u ^ 2 - c ^ 2 = (u + c) * (u - c) by ring, norm_mul]
    exact mul_pos hup_pos hum_pos
  have hAB_pos : 0 < ‖A - B‖ := by
    dsimp [A, B]
    rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, norm_mul]
    exact mul_pos huvp_pos huvm_pos
  have hABC_sum : ‖A‖ + ‖B‖ + ‖C‖ = 1 := by
    dsimp [A, B, C]
    rw [norm_pow, norm_pow, norm_pow, unit4_haar_norm_sq_sum hc, hI]
  obtain ⟨h3_ge, h3_eq⟩ := three_complex_inv_sqrt_sub_ge hBC_pos hCA_pos hAB_pos hABC_sum
  have hCA_rev : ‖u ^ 2 - c ^ 2‖ = ‖C - A‖ := norm_sub_rev (u ^ 2) (c ^ 2)
  have hU_decomp : potentialEnergyC 1 m4 z =
      ((‖v + c‖)⁻¹ + (‖v - c‖)⁻¹) + ((‖u + c‖)⁻¹ + (‖u - c‖)⁻¹) +
      ((‖u + v‖)⁻¹ + (‖u - v‖)⁻¹) := by
    rw [unit4_potential_eq_sum_inv, Fin.sum_univ_six, he0, he1, he2, he3, he4, he5]
    dsimp [u, v, c]
    ring
  rw [hCA_rev] at huc_ge huc_eq
  have h2_3 : 4 * Real.sqrt 2 + 2 ≤
      2 / Real.sqrt ‖B - C‖ + 2 / Real.sqrt ‖C - A‖ + 2 / Real.sqrt ‖A - B‖ := by
    simp only [div_eq_mul_inv]; linarith
  refine ⟨by rw [hU_decomp]; dsimp [B, C, A] at h2_3; linarith, fun hU_eq => ?_⟩
  rw [hU_decomp] at hU_eq
  have hvc_tight : (‖v + c‖)⁻¹ + (‖v - c‖)⁻¹ = 2 / Real.sqrt ‖B - C‖ := by
    dsimp [B, C, A] at h2_3 ⊢; linarith
  have huc_tight : (‖u + c‖)⁻¹ + (‖u - c‖)⁻¹ = 2 / Real.sqrt ‖C - A‖ := by
    dsimp [B, C, A] at h2_3 ⊢; linarith
  have huv_tight : (‖u + v‖)⁻¹ + (‖u - v‖)⁻¹ = 2 / Real.sqrt ‖A - B‖ := by
    dsimp [B, C, A] at h2_3 ⊢; linarith
  have h3_tight : (Real.sqrt ‖B - C‖)⁻¹ + (Real.sqrt ‖C - A‖)⁻¹ + (Real.sqrt ‖A - B‖)⁻¹ =
      2 * Real.sqrt 2 + 1 := by
    simp only [div_eq_mul_inv] at hvc_tight huc_tight huv_tight
    linarith
  obtain ⟨he0_sq, he5_sq, _⟩ := hvc_eq hvc_tight
  obtain ⟨he1_sq, he4_sq, _⟩ := huc_eq huc_tight
  obtain ⟨he2_sq, he3_sq, _⟩ := huv_eq huv_tight
  have hAn : ‖A‖ = ‖u‖ ^ 2 := norm_pow u 2
  have hBn : ‖B‖ = ‖v‖ ^ 2 := norm_pow v 2
  have hCn : ‖C‖ = ‖c‖ ^ 2 := norm_pow c 2
  rcases h3_eq h3_tight with
      ⟨hA, hB, hC, _, _, _⟩ | ⟨hB, hC, hA, _, _, _⟩ | ⟨hC, hA, hB, _, _, _⟩
  · rw [hAn] at hA; rw [hBn] at hB; rw [hCn] at hC
    intro e; fin_cases e
    · left; dsimp; rw [he0]; dsimp [v, c] at he0_sq ⊢; linarith
    · left; dsimp; rw [he1]; dsimp [u, c] at he1_sq ⊢; linarith
    · right; dsimp; rw [he2]; dsimp [u, v] at he2_sq ⊢; linarith
    · right; dsimp; rw [he3]; dsimp [u, v] at he3_sq ⊢; linarith
    · left; dsimp; rw [he4]; dsimp [u, c] at he4_sq ⊢; linarith
    · left; dsimp; rw [he5]; dsimp [v, c] at he5_sq ⊢; linarith
  · rw [hAn] at hA; rw [hBn] at hB; rw [hCn] at hC
    intro e; fin_cases e
    · right; dsimp; rw [he0]; dsimp [v, c] at he0_sq ⊢; linarith
    · left; dsimp; rw [he1]; dsimp [u, c] at he1_sq ⊢; linarith
    · left; dsimp; rw [he2]; dsimp [u, v] at he2_sq ⊢; linarith
    · left; dsimp; rw [he3]; dsimp [u, v] at he3_sq ⊢; linarith
    · left; dsimp; rw [he4]; dsimp [u, c] at he4_sq ⊢; linarith
    · right; dsimp; rw [he5]; dsimp [v, c] at he5_sq ⊢; linarith
  · rw [hAn] at hA; rw [hBn] at hB; rw [hCn] at hC
    intro e; fin_cases e
    · left; dsimp; rw [he0]; dsimp [v, c] at he0_sq ⊢; linarith
    · right; dsimp; rw [he1]; dsimp [u, c] at he1_sq ⊢; linarith
    · left; dsimp; rw [he2]; dsimp [u, v] at he2_sq ⊢; linarith
    · left; dsimp; rw [he3]; dsimp [u, v] at he3_sq ⊢; linarith
    · right; dsimp; rw [he4]; dsimp [u, c] at he4_sq ⊢; linarith
    · left; dsimp; rw [he5]; dsimp [v, c] at he5_sq ⊢; linarith

/-- **Unconditional Zero-Dimension Closure at the Square Minimum (`U₀ = 4√2 + 2`, `0 sorry`):**
Any centered unit-inertia unit-mass `Fin 4` Newtonian trajectory achieving `U₀ = 4 * √2 + 2`
has `sqDistZariskiDim a b z ≤ 0` (excluding `d = 1, 2, 3` simultaneously at `U_\square`). -/
theorem sqDistZariskiDim_le_zero_at_square_potential
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hUsq : ∀ t ∈ Ioo a b, potentialEnergyC 1 m4 (z t) = 4 * Real.sqrt 2 + 2) :
    sqDistZariskiDim a b z ≤ 0 := by
  let t0 : ℝ := (a + b) / 2
  have ht0 : t0 ∈ Ioo a b := ⟨by dsimp [t0]; linarith [hSol.hab], by dsimp [t0]; linarith [hSol.hab]⟩
  have hconst_e : ∀ e : Fin 6, ∀ t ∈ Ioo a b, sqDistVec (z t) e = sqDistVec (z t0) e := by
    intro e t ht
    let p : Polynomial ℝ := (Polynomial.X - Polynomial.C (1 / 2)) * (Polynomial.X - 1)
    have hp_ne : p ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      dsimp [p] at hev
      simp at hev
    have hp_zero : ∀ s ∈ Ioo a b, Polynomial.eval (distEdge (z s) e ^ 2) p = 0 := by
      intro s hs
      have hcases := (unit_inertia_four_equal_U_ge_square
        (hSol.collisionFree s hs) (hcent s) (hI s hs)).2 (hUsq s hs) e
      dsimp [p]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one]
      rcases hcases with h12 | h1
      · rw [h12, sub_self, zero_mul]
      · rw [h1, sub_self, mul_zero]
    have hcont : ContinuousOn (fun s => distEdge (z s) e ^ 2) (Ioo a b) := by
      have hz2 : ContinuousOn (fun s => z s (sqDistPair e).2) (Ioo a b) :=
        fun s hs => (hSol.hasDeriv_pos s hs _).continuousAt.continuousWithinAt
      have hz1 : ContinuousOn (fun s => z s (sqDistPair e).1) (Ioo a b) :=
        fun s hs => (hSol.hasDeriv_pos s hs _).continuousAt.continuousWithinAt
      exact (hz2.sub hz1).norm.pow 2
    have heq_r := constant_on_Ioo_of_eval_eq_zero hcont hp_ne hp_zero t ht t0 ht0
    dsimp [sqDistVec_apply]
    exact congrArg Complex.ofReal heq_r
  have hmax_le : MvPolynomial.vanishingIdeal ℂ ({sqDistVec (z t0)} : Set (Fin 6 → ℂ)) ≤
      sqDistVanishingIdeal a b z := by
    intro f hf
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [Function.comp_apply]
    have hpt : sqDistVec (z t) = sqDistVec (z t0) := funext fun e => hconst_e e t ht
    rw [hpt]; exact hf
  have hmax : (MvPolynomial.vanishingIdeal ℂ ({sqDistVec (z t0)} : Set (Fin 6 → ℂ))).IsMaximal :=
    inferInstance
  have hnot_top : sqDistVanishingIdeal a b z ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 6) ℂ) ∈ sqDistVanishingIdeal a b z := by
      rw [htop]; trivial
    rw [sqDistVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff] at h1
    have h10 := h1 (sqDistVec (z t0)) ⟨t0, ht0, rfl⟩
    simp at h10
  have heq_id : sqDistVanishingIdeal a b z =
      MvPolynomial.vanishingIdeal ℂ ({sqDistVec (z t0)} : Set (Fin 6 → ℂ)) :=
    (hmax.eq_of_le hnot_top hmax_le).symm
  have : (sqDistVanishingIdeal a b z).IsMaximal := by rw [heq_id]; exact hmax
  rw [sqDistZariskiDim,
      @ringKrullDim_eq_zero_of_field _ (Ideal.Quotient.field (sqDistVanishingIdeal a b z))]

/-! ## 3. Unit-Inertia Rectangle Family & Strict Nonsquare Level Hit for `U₀ > 4√2 + 2` -/

noncomputable def unitRectConfig (u : ℝ) : Fin 4 → ℂ
  | 0 => (((1 - u ^ 2) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) +
           (((2 * u) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I
  | 1 => ((-(1 - u ^ 2) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) +
           (((2 * u) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I
  | 2 => ((-(1 - u ^ 2) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) -
           (((2 * u) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I
  | 3 => (((1 - u ^ 2) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) -
           (((2 * u) / (2 * (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I

lemma unitRectConfig_properties {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (unitRectConfig u) ∧
    centerOfMassC m4 (unitRectConfig u) = 0 ∧
    momentOfInertiaC m4 (unitRectConfig u) = 1 ∧
    potentialEnergyC 1 m4 (unitRectConfig u) =
      2 * (1 + u ^ 2) / (1 - u ^ 2) + (1 + u ^ 2) / u + 2 := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1pu2 : 0 < 1 + u ^ 2 := by positivity
  have hcent : centerOfMassC m4 (unitRectConfig u) = 0 := by
    unfold centerOfMassC totalMass m4
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [unitRectConfig]
    push_cast
    ring
  have hnorm_k : ∀ k : Fin 4, ‖unitRectConfig u k‖ ^ 2 = 1 / 4 := by
    intro k
    fin_cases k <;>
      (dsimp only [ Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitRectConfig ]
       rw [← dotC_self_eq_norm_sq, dotC]
       simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
         Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.I_re, Complex.I_im]
       field_simp [h1pu2.ne']
       ring)
  have hI : momentOfInertiaC m4 (unitRectConfig u) = 1 := by
    rw [unit4_inertia_eq hcent, hnorm_k 0, hnorm_k 1, hnorm_k 2, hnorm_k 3]
    norm_num
  have hd0 : distEdge (unitRectConfig u) 0 = (1 - u ^ 2) / (1 + u ^ 2) := by
    have hsq : distEdge (unitRectConfig u) 0 ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd5 : distEdge (unitRectConfig u) 5 = (1 - u ^ 2) / (1 + u ^ 2) := by
    have hsq : distEdge (unitRectConfig u) 5 ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd2 : distEdge (unitRectConfig u) 2 = (2 * u) / (1 + u ^ 2) := by
    have hsq : distEdge (unitRectConfig u) 2 ^ 2 = ((2 * u) / (1 + u ^ 2)) ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd3 : distEdge (unitRectConfig u) 3 = (2 * u) / (1 + u ^ 2) := by
    have hsq : distEdge (unitRectConfig u) 3 ^ 2 = ((2 * u) / (1 + u ^ 2)) ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hd1 : distEdge (unitRectConfig u) 1 = 1 := by
    have hsq : distEdge (unitRectConfig u) 1 ^ 2 = 1 ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hd4 : distEdge (unitRectConfig u) 4 = 1 := by
    have hsq : distEdge (unitRectConfig u) 4 ^ 2 = 1 ^ 2 := by
      dsimp only [distEdge, sqDistPair, Matrix.cons_val, unitRectConfig]
      rw [← dotC_self_eq_norm_sq, dotC]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [h1pu2.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hinj : Function.Injective (unitRectConfig u) := by
    intro i j hij
    by_contra hne
    have hdist0 : distEdge (unitRectConfig u) (sqDistEdgeIdx i j) = 0 := by
      unfold distEdge
      rcases sqDistPair_sqDistEdgeIdx hne with hp | hp <;>
        rw [hp] <;> simp [hij]
    have hpos_all : ∀ e : Fin 6, 0 < distEdge (unitRectConfig u) e := by
      intro e
      fin_cases e
      · dsimp; rw [hd0]; positivity
      · dsimp; rw [hd1]; positivity
      · dsimp; rw [hd2]; positivity
      · dsimp; rw [hd3]; positivity
      · dsimp; rw [hd4]; positivity
      · dsimp; rw [hd5]; positivity
    exact (hpos_all (sqDistEdgeIdx i j)).ne' hdist0
  have hU : potentialEnergyC 1 m4 (unitRectConfig u) =
      2 * (1 + u ^ 2) / (1 - u ^ 2) + (1 + u ^ 2) / u + 2 := by
    rw [unit4_potential_eq_sum_inv, Fin.sum_univ_six, hd0, hd1, hd2, hd3, hd4, hd5]
    field_simp [hu0.ne', h1mu2.ne', h1pu2.ne']
    ring
  exact ⟨hinj, hcent, hI, hU⟩

/-- **Strict Nonsquare Rectangle Level Hit (`0 sorry`):**
For every `U₀ > 4 * √2 + 2`, there exists `u_* ∈ Ioo 0 (√2 - 1)` (`u_* ∈ Ioo 0 1` and
`u_* ^ 2 + 2 * u_* - 1 < 0`) such that `unitRectConfig u_*` is collision-free, centered,
unit-inertia, and has `potentialEnergyC 1 m4 (unitRectConfig u_*) = U₀`. -/
theorem exists_nonsquare_unitRect_of_gt_square_potential {U0 : ℝ}
    (hU0 : 4 * Real.sqrt 2 + 2 < U0) :
    ∃ u_star ∈ Ioo (0 : ℝ) (Real.sqrt 2 - 1),
      u_star ∈ Ioo (0 : ℝ) 1 ∧
      u_star ^ 2 + 2 * u_star - 1 < 0 ∧
      Function.Injective (unitRectConfig u_star) ∧
      centerOfMassC m4 (unitRectConfig u_star) = 0 ∧
      momentOfInertiaC m4 (unitRectConfig u_star) = 1 ∧
      potentialEnergyC 1 m4 (unitRectConfig u_star) = U0 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    have : (141 / 100 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hs2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hs2_sq]; norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  let b := Real.sqrt 2 - 1
  have hb_pos : (41 / 100 : ℝ) < b := by dsimp [b]; linarith
  have hb_lt1 : b < (1 / 2 : ℝ) := by dsimp [b]; linarith
  let a := 1 / (U0 + 1)
  have hU0_gt7 : (7 : ℝ) < U0 := by linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < (1 / 8 : ℝ) := by
    dsimp [a]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hab : a < b := by linarith
  let f : ℝ → ℝ := fun u => 2 * (1 + u ^ 2) / (1 - u ^ 2) + (1 + u ^ 2) / u + 2
  have hfb : f b = 4 * Real.sqrt 2 + 2 := by
    dsimp [f, b]
    have hb_ne : Real.sqrt 2 - 1 ≠ 0 := by linarith
    have h1mb2 : 1 - (Real.sqrt 2 - 1) ^ 2 = 2 * (Real.sqrt 2 - 1) := by nlinarith
    have h1mb2_ne : 1 - (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by linarith
    rw [h1mb2]
    have h1pb2 : 1 + (Real.sqrt 2 - 1) ^ 2 = 4 - 2 * Real.sqrt 2 := by nlinarith
    rw [h1pb2]
    have hq : (4 - 2 * Real.sqrt 2) / (Real.sqrt 2 - 1) = 2 * Real.sqrt 2 := by
      rw [div_eq_iff hb_ne]; nlinarith
    have hq2 : 2 * (4 - 2 * Real.sqrt 2) / (2 * (Real.sqrt 2 - 1)) = 2 * Real.sqrt 2 := by
      have h2ne : 2 * (Real.sqrt 2 - 1) ≠ 0 := mul_ne_zero two_ne_zero hb_ne
      rw [div_eq_iff h2ne]; nlinarith
    rw [hq, hq2]; ring
  have hfa : U0 < f a := by
    dsimp [f, a]
    have h1ma2_pos : 0 < 1 - a ^ 2 := by nlinarith
    have hterm1 : 0 < 2 * (1 + a ^ 2) / (1 - a ^ 2) := by positivity
    have hterm2 : U0 + 1 < (1 + a ^ 2) / a := by
      have h1 : 1 / a = U0 + 1 := one_div_one_div (U0 + 1)
      have h2 : (1 + a ^ 2) / a = 1 / a + a := by field_simp [ha_pos.ne']
      linarith
    dsimp [a] at hterm1 hterm2
    linarith
  have hcont_f : ContinuousOn f (Icc a b) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 (by linarith)
    have h1mu2_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
    exact (((((continuous_const.add (continuous_id.pow 2)).const_mul 2).continuousWithinAt.div
      (continuous_const.sub (continuous_id.pow 2)).continuousWithinAt h1mu2_ne).add
      ((continuous_const.add (continuous_id.pow 2)).continuousWithinAt.div
        continuous_id.continuousWithinAt hu_pos.ne')).add continuousWithinAt_const)
  have hmem : U0 ∈ Icc (f b) (f a) := ⟨by rw [hfb]; exact hU0.le, hfa.le⟩
  obtain ⟨u_star, hu_cc, hfu_eq⟩ := intermediate_value_Icc' hab.le hcont_f hmem
  have hu_gt_a : a < u_star := lt_of_le_of_ne hu_cc.1 (fun h => by rw [← h] at hfu_eq; linarith)
  have hu_lt_b : u_star < b := lt_of_le_of_ne hu_cc.2 (fun h => by rw [h, hfb] at hfu_eq; linarith)
  have hu_in01 : u_star ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha_pos hu_gt_a, lt_trans hu_lt_b (by linarith)⟩
  have hsq_neg : u_star ^ 2 + 2 * u_star - 1 < 0 := by
    have hfac : u_star ^ 2 + 2 * u_star - 1 = (u_star - b) * (u_star + Real.sqrt 2 + 1) := by
      dsimp [b]; nlinarith
    rw [hfac]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hu_lt_b) (by linarith [hu_in01.1])
  obtain ⟨hinj, hcent, hI, hU_val⟩ := unitRectConfig_properties hu_in01
  exact ⟨u_star, ⟨hu_in01.1, hu_lt_b⟩, hu_in01, hsq_neg, hinj, hcent, hI, hU_val.trans hfu_eq⟩

/-! ## 4. Projective Nullstellensatz Minor Elimination (`C_A * R_A` Determinant Theorem) -/

/-- **Projective Nullstellensatz Minor Elimination (`0 sorry`):**
Let `A` be a commutative `ℂ`-algebra and `H : Fin m → MvPolynomial (Fin n) A` (`n ≥ 1`) be
homogeneous polynomials of degrees `d : Fin m → ℕ`! If at `ev_* : A →ₐ[ℂ] ℂ`, the only common
complex zero `v ∈ ℂⁿ` of `H_* k` is `v = 0`, then there exists `Δ ∈ A` with `ev_* Δ = 1` such that
at EVERY `ev : A →ₐ[ℂ] ℂ` admitting a nonzero common root `v ∈ ℂⁿ \ {0}`, we have `ev Δ = 0`. -/
theorem projective_nullstellensatz_minor_elimination
    {A : Type*} [CommRing A] [Algebra ℂ A]
    {n m : ℕ} [NeZero n]
    (d : Fin m → ℕ) (H : Fin m → MvPolynomial (Fin n) A)
    (h_hom : ∀ k : Fin m, (H k).IsHomogeneous (d k))
    (ev_star : A →ₐ[ℂ] ℂ)
    (h_trivial : ∀ v : Fin n → ℂ,
      (∀ k : Fin m, MvPolynomial.aeval v (MvPolynomial.map ev_star.toRingHom (H k)) = 0) →
      v = 0) :
    ∃ Δ : A, ev_star Δ = 1 ∧
      ∀ (ev : A →ₐ[ℂ] ℂ) (v : Fin n → ℂ), v ≠ 0 →
        (∀ k : Fin m, MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom (H k)) = 0) →
        ev Δ = 0 := by
  classical
  let H_star : Fin m → MvPolynomial (Fin n) ℂ :=
    fun k => MvPolynomial.map ev_star.toRingHom (H k)
  have h_hom_star : ∀ k : Fin m, (H_star k).IsHomogeneous (d k) :=
    fun k => (h_hom k).map ev_star.toRingHom
  let I_star : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range H_star)
  -- Step 1: By affine Hilbert Nullstellensatz over ℂ, every `X i` lies in `I_star.radical`
  have h_rad : ∀ i : Fin n, ∃ e : ℕ, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ e ∈ I_star := by
    intro i
    have hmem_van : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ∈
        MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I_star) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      have hv0 : v = 0 := h_trivial v fun k => hv (H_star k) (Ideal.subset_span ⟨k, rfl⟩)
      rw [hv0]; simp
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_van
    exact Ideal.mem_radical_iff.mp hmem_van
  choose expOf hexpOf using h_rad
  let E : ℕ := 1 + ∑ i : Fin n, expOf i
  have hE_pos : 1 ≤ E := Nat.le_add_right 1 _
  have hX_pow_mem : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ E ∈ I_star := by
    intro i
    have hle : expOf i ≤ E := by
      have : expOf i ≤ ∑ j : Fin n, expOf j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, pow_add]
    exact I_star.mul_mem_right _ (hexpOf i)
  let D : ℕ := n * E
  have hD_pos : 1 ≤ D := by
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact Nat.mul_le_mul hn_pos hE_pos
  -- Step 2: Every degree-D monomial lies in I_star (pigeonhole on exponents)
  have hmon_mem : ∀ α : Fin n →₀ ℕ, α.degree = D →
      (MvPolynomial.monomial α (1 : ℂ)) ∈ I_star := by
    intro α hdeg
    have hex_ge : ∃ i : Fin n, E ≤ α i := by
      by_contra hall
      have hall' : ∀ i : Fin n, α i < E := fun i => lt_of_not_ge fun h => hall ⟨i, h⟩
      have hdeg_eq : α.degree = ∑ i : Fin n, α i := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
        simp [Finsupp.sum_fintype]
      have hsum_lt : (∑ i : Fin n, α i) < ∑ _i : Fin n, E :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hall' i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    rcases hex_ge with ⟨i, hi⟩
    let β : Fin n →₀ ℕ := α - Finsupp.single i E
    have hα_eq : α = Finsupp.single i E + β := by
      ext j
      simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hX_eq : (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ E =
        MvPolynomial.monomial (Finsupp.single i E) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hprod : MvPolynomial.monomial α (1 : ℂ) =
        ((MvPolynomial.X i) ^ E) * MvPolynomial.monomial β 1 := by
      rw [hX_eq, MvPolynomial.monomial_mul_monomial, one_mul, ← hα_eq]
    rw [hprod]
    exact I_star.mul_mem_right _ (hX_pow_mem i)
  -- Step 3: Finite index types `MonD` (monomials of degree D) and `ShiftIdx` (`(k, β)` with `β.degree + d k = D`)
  let MonLe (B : ℕ) : Type := { α : Fin n →₀ ℕ // ∀ i, α i ≤ B }
  have hFinMonLe : ∀ B : ℕ, Finite (MonLe B) := fun B =>
    Finite.of_injective
      (fun (x : MonLe B) (i : Fin n) => (⟨x.1 i, Nat.lt_succ_of_le (x.2 i)⟩ : Fin (B + 1)))
      (fun x y h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
  have hdeg_le_apply : ∀ (α : Fin n →₀ ℕ) (i : Fin n), α i ≤ α.degree := fun α i => by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
    simp only [smul_eq_mul, mul_one]
    have hsum : α.sum (fun _ v => v) = ∑ j : Fin n, α j := by
      simp [Finsupp.sum_fintype]
    rw [hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let MonD : Type := { α : Fin n →₀ ℕ // α.degree = D }
  have hFinMonD : Finite MonD := by
    have := hFinMonLe D
    exact Finite.of_injective
      (fun x : MonD => (⟨x.1, fun i => (hdeg_le_apply x.1 i).trans x.2.le⟩ : MonLe D))
      (fun x y h => Subtype.ext (congrArg (Subtype.val : MonLe D → _) h))
  let _ : Fintype MonD := Fintype.ofFinite MonD
  let ShiftIdx : Type := { p : Fin m × (Fin n →₀ ℕ) // p.2.degree + d p.1 = D }
  have hFinShift : Finite ShiftIdx := by
    have := hFinMonLe D
    exact Finite.of_injective
      (fun p : ShiftIdx =>
        ((p.1.1, ⟨p.1.2, fun i => (hdeg_le_apply p.1.2 i).trans (by omega)⟩) :
          Fin m × MonLe D))
      (fun p q h => Subtype.ext (Prod.ext
        (congrArg (Prod.fst : Fin m × MonLe D → Fin m) h)
        (congrArg (Subtype.val : MonLe D → _)
          (congrArg (Prod.snd : Fin m × MonLe D → MonLe D) h))))
  let _ : Fintype ShiftIdx := Fintype.ofFinite ShiftIdx
  -- Homogeneous decomposition of any `p ∈ I_star` of degree D in terms of `ShiftIdx`:
  have h_hom_span : ∀ α : MonD, ∃ c : ShiftIdx → ℂ,
      MvPolynomial.monomial α.1 (1 : ℂ) =
        ∑ j : ShiftIdx, MvPolynomial.C (c j) *
          (MvPolynomial.monomial j.1.2 1 * H_star j.1.1) := by
    intro α
    have hmem := hmon_mem α.1 α.2
    dsimp only [I_star] at hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨q, hq⟩
    -- Project `∑ k, q k * H_star k = monomial α.1 1` to homogeneous degree D:
    have hcomp := congrArg (MvPolynomial.homogeneousComponent D) hq
    have hrhs : MvPolynomial.homogeneousComponent D (MvPolynomial.monomial α.1 (1 : ℂ)) =
        MvPolynomial.monomial α.1 (1 : ℂ) :=
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial 1 α.2)
    rw [hrhs, Finsupp.sum, map_sum] at hcomp
    -- For each `k : Fin m` and `f : MvPolynomial (Fin n) ℂ`, expand `f` into monomials:
    have hterm : ∀ (k : Fin m) (f : MvPolynomial (Fin n) ℂ),
        MvPolynomial.homogeneousComponent D (f * H_star k) =
          ∑ j : ShiftIdx,
            MvPolynomial.C (if j.1.1 = k then f.coeff j.1.2 else 0) *
              (MvPolynomial.monomial j.1.2 1 * H_star j.1.1) := by
      intro k f
      conv_lhs => rw [f.as_sum]
      rw [Finset.sum_mul, map_sum]
      have hsingle : ∀ β ∈ f.support,
          MvPolynomial.homogeneousComponent D (MvPolynomial.monomial β (f.coeff β) * H_star k) =
            if β.degree + d k = D then
              MvPolynomial.C (f.coeff β) * (MvPolynomial.monomial β 1 * H_star k)
            else 0 := by
        intro β _
        have hm_eq : MvPolynomial.monomial β (f.coeff β) * H_star k =
            MvPolynomial.C (f.coeff β) * (MvPolynomial.monomial β 1 * H_star k) := by
          rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
        have hhom_prod : (MvPolynomial.monomial β (f.coeff β) * H_star k).IsHomogeneous
            (β.degree + d k) :=
          (MvPolynomial.isHomogeneous_monomial (f.coeff β) rfl).mul (h_hom_star k)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom_prod]
        by_cases hβ : β.degree + d k = D
        · simp [hβ, hm_eq]
        · have hβ' : ¬(D = β.degree + d k) := fun h => hβ h.symm
          simp [hβ, hβ']
      rw [Finset.sum_congr rfl hsingle]
      -- Match the sum over `f.support` with the sum over `ShiftIdx`:
      symm
      calc ∑ j : ShiftIdx,
            MvPolynomial.C (if j.1.1 = k then f.coeff j.1.2 else 0) *
              (MvPolynomial.monomial j.1.2 1 * H_star j.1.1)
          = ∑ j ∈ Finset.univ.filter (fun j : ShiftIdx => j.1.1 = k ∧ j.1.2 ∈ f.support),
              MvPolynomial.C (if j.1.1 = k then f.coeff j.1.2 else 0) *
                (MvPolynomial.monomial j.1.2 1 * H_star j.1.1) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
            by_cases hjk : j.1.1 = k
            · have hns : j.1.2 ∉ f.support := fun hs =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hs⟩)
              simp [hjk, MvPolynomial.notMem_support_iff.mp hns]
            · simp [hjk]
        _ = ∑ j ∈ Finset.univ.filter (fun j : ShiftIdx => j.1.1 = k ∧ j.1.2 ∈ f.support),
              MvPolynomial.C (f.coeff j.1.2) *
                (MvPolynomial.monomial j.1.2 1 * H_star k) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_filter] at hj
            simp [hj.2.1]
        _ = ∑ β ∈ f.support.filter (fun β => β.degree + d k = D),
              MvPolynomial.C (f.coeff β) * (MvPolynomial.monomial β 1 * H_star k) := by
            refine Finset.sum_bij
              (fun (j : ShiftIdx) _ => j.1.2)
              (fun j hj => by
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.2.2, hj.2.1 ▸ j.2⟩)
              (fun j₁ hj₁ j₂ hj₂ hβ_eq => by
                rw [Finset.mem_filter] at hj₁ hj₂
                exact Subtype.ext (Prod.ext (hj₁.2.1.trans hj₂.2.1.symm) hβ_eq))
              (fun β hβ => by
                rw [Finset.mem_filter] at hβ
                refine ⟨⟨(k, β), hβ.2⟩, ?_, rfl⟩
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, rfl, hβ.1⟩)
              (fun _ _ => rfl)
        _ = ∑ β ∈ f.support,
              if β.degree + d k = D then
                MvPolynomial.C (f.coeff β) * (MvPolynomial.monomial β 1 * H_star k)
              else 0 := by
            rw [Finset.sum_filter]
    refine ⟨fun j => ∑ k ∈ q.support, if j.1.1 = k then (q k).coeff j.1.2 else 0, ?_⟩
    rw [← hcomp]
    have hsum_eq : (∑ x ∈ q.support, MvPolynomial.homogeneousComponent D (q x • H_star x)) =
        ∑ x ∈ q.support, ∑ j : ShiftIdx,
          MvPolynomial.C (if j.1.1 = x then (q x).coeff j.1.2 else 0) *
            (MvPolynomial.monomial j.1.2 1 * H_star j.1.1) :=
      Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, hterm k (q k)]
    rw [hsum_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
  choose C_fn hC_fn using h_hom_span
  -- Step 4: Construct `C_A : Matrix MonD ShiftIdx A`, `R_A : Matrix ShiftIdx MonD A`,
  -- and `Δ := (C_A * R_A).det ∈ A`!
  let C_A : Matrix MonD ShiftIdx A := Matrix.of fun α j => algebraMap ℂ A (C_fn α j)
  let R_A : Matrix ShiftIdx MonD A :=
    Matrix.of fun j α => (MvPolynomial.monomial j.1.2 (1 : A) * H j.1.1).coeff α.1
  let M_A : Matrix MonD MonD A := C_A * R_A
  let Δ : A := M_A.det
  refine ⟨Δ, ?_, ?_⟩
  · -- Prove `ev_star Δ = 1`:
    have hmap_det : ev_star Δ = (M_A.map ev_star.toRingHom).det := by
      simpa [Δ, RingHom.mapMatrix_apply] using RingHom.map_det ev_star.toRingHom M_A
    rw [hmap_det]
    have hM_one : M_A.map ev_star.toRingHom = 1 := by
      ext α γ
      dsimp only [M_A]
      rw [Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.one_apply]
      have hterm_map : ∀ j : ShiftIdx,
          ev_star.toRingHom (C_A α j * R_A j γ) =
            C_fn α j * (MvPolynomial.monomial j.1.2 (1 : ℂ) * H_star j.1.1).coeff γ.1 := by
        intro j
        rw [map_mul]
        dsimp only [C_A, R_A, Matrix.of_apply]
        have h1 : ev_star.toRingHom ((algebraMap ℂ A) (C_fn α j)) = C_fn α j :=
          ev_star.commutes (C_fn α j)
        have hm : MvPolynomial.map ev_star.toRingHom
            (MvPolynomial.monomial j.1.2 (1 : A) * H j.1.1) =
            MvPolynomial.monomial j.1.2 (1 : ℂ) * H_star j.1.1 := by
          rw [map_mul, MvPolynomial.map_monomial, map_one]
        have h2 : ev_star.toRingHom ((MvPolynomial.monomial j.1.2 (1 : A) * H j.1.1).coeff γ.1) =
            (MvPolynomial.monomial j.1.2 (1 : ℂ) * H_star j.1.1).coeff γ.1 := by
          rw [← hm, MvPolynomial.coeff_map]
        rw [h1, h2]
      simp_rw [hterm_map]
      have hpoly := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff γ.1) (hC_fn α)
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum] at hpoly
      simp only [MvPolynomial.coeff_C_mul] at hpoly
      rw [← hpoly]
      by_cases hαγ : α = γ
      · subst hαγ; simp
      · have hne_val : α.1 ≠ γ.1 := fun h => hαγ (Subtype.ext h)
        simp [hne_val, hαγ]
    rw [hM_one, Matrix.det_one]
  · -- Prove `ev Δ = 0` whenever `v ∈ ℂⁿ \ {0}` satisfies `(ev (H k))(v) = 0` for all `k`:
    intro ev v hv_ne hv_zero
    have hex_i : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      exact hv_ne (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
    rcases hex_i with ⟨i0, hvi0⟩
    let w : MonD → ℂ := fun α => ∏ i : Fin n, (v i) ^ (α.1 i)
    have hw_ne : w ≠ 0 := by
      intro hw0
      let α0 : MonD := ⟨Finsupp.single i0 D, by simp [Finsupp.degree_single]⟩
      have hwα0 := congrFun hw0 α0
      dsimp only [w, α0] at hwα0
      rw [Finset.prod_eq_single i0
        (fun j _ hji => by simp [Finsupp.single_eq_of_ne hji])
        (fun h => absurd (Finset.mem_univ i0) h)] at hwα0
      simp only [Finsupp.single_eq_same] at hwα0
      exact pow_ne_zero D hvi0 hwα0
    let M_ev : Matrix MonD MonD ℂ := M_A.map ev.toRingHom
    have hmap_det : ev Δ = M_ev.det := by
      simpa [Δ, M_ev, RingHom.mapMatrix_apply] using RingHom.map_det ev.toRingHom M_A
    rw [hmap_det]
    have hR_kill : ∀ j : ShiftIdx,
        (∑ α : MonD, ev.toRingHom (R_A j α) * w α) = 0 := by
      intro j
      let P_j : MvPolynomial (Fin n) ℂ :=
        MvPolynomial.monomial j.1.2 (1 : ℂ) * MvPolynomial.map ev.toRingHom (H j.1.1)
      have hP_hom : P_j.IsHomogeneous D := by
        rw [← j.2]
        exact (MvPolynomial.isHomogeneous_monomial 1 rfl).mul ((h_hom j.1.1).map ev.toRingHom)
      have hP_eval : MvPolynomial.aeval v P_j = 0 := by
        dsimp only [P_j]
        rw [map_mul, hv_zero j.1.1, mul_zero]
      have hcoeff_Pj : ∀ α : MonD, ev.toRingHom (R_A j α) = P_j.coeff α.1 := by
        intro α
        dsimp only [R_A, P_j, Matrix.of_apply]
        have hm : MvPolynomial.map ev.toRingHom
            (MvPolynomial.monomial j.1.2 (1 : A) * H j.1.1) =
            MvPolynomial.monomial j.1.2 (1 : ℂ) * MvPolynomial.map ev.toRingHom (H j.1.1) := by
          rw [map_mul, MvPolynomial.map_monomial, map_one]
        rw [← hm, MvPolynomial.coeff_map]
      simp_rw [hcoeff_Pj]
      -- Show `MvPolynomial.aeval v P_j = ∑ α : MonD, P_j.coeff α.1 * w α`:
      rw [← hP_eval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      symm
      calc ∑ x ∈ P_j.support, (algebraMap ℂ ℂ) (P_j.coeff x) * ∏ i : Fin n, v i ^ x i
          = ∑ x ∈ P_j.support, P_j.coeff x * ∏ i : Fin n, v i ^ x i := by simp
        _ = ∑ α ∈ Finset.univ.filter (fun α : MonD => α.1 ∈ P_j.support),
              P_j.coeff α.1 * w α := by
            refine Finset.sum_bij
              (fun (x : Fin n →₀ ℕ) (hx : x ∈ P_j.support) =>
                (⟨x, by
                  have h := hP_hom (MvPolynomial.mem_support_iff.mp hx)
                  rw [Finsupp.degree_eq_weight_one]
                  exact h⟩ : MonD))
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun α hα => ⟨α.1, (Finset.mem_filter.mp hα).2, Subtype.ext rfl⟩)
              (fun _ _ => rfl)
        _ = ∑ α : MonD, P_j.coeff α.1 * w α := by
            refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot => ?_
            have hns : α.1 ∉ P_j.support := fun hs =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
            rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]
    have hM_kill : M_ev.mulVec w = 0 := by
      ext α
      dsimp only [M_ev, M_A]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
        map_sum, Finset.sum_mul, Pi.zero_apply]
      have hinner : ∀ x : MonD, ∀ j : ShiftIdx,
          ev.toRingHom (C_A α j * R_A j x) * w x =
            C_fn α j * (ev.toRingHom (R_A j x) * w x) := by
        intro x j
        rw [map_mul]
        dsimp only [C_A, Matrix.of_apply]
        have h1 : ev.toRingHom ((algebraMap ℂ A) (C_fn α j)) = C_fn α j :=
          ev.commutes (C_fn α j)
        rw [h1, mul_assoc]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hR_kill j, mul_zero]
    by_contra hdet_ne
    have hunit : IsUnit M_ev.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hleft := Matrix.nonsing_inv_mul M_ev hunit
    have hw0 : w = 0 := by
      calc w = (1 : Matrix MonD MonD ℂ).mulVec w := (Matrix.one_mulVec w).symm
        _ = (M_ev⁻¹ * M_ev).mulVec w := by rw [hleft]
        _ = M_ev⁻¹.mulVec (M_ev.mulVec w) := (Matrix.mulVec_mulVec w M_ev⁻¹ M_ev).symm
        _ = M_ev⁻¹.mulVec 0 := by rw [hM_kill]
        _ = 0 := Matrix.mulVec_zero _
    exact hw_ne hw0

/-! ## 5. Nonsquare Rectangle Complex Velocity Linear & Fifth-Derivative Reductions (`0 sorry`) -/

/-- At any nonsquare rectangle parameterized by `x = 1 - u²`, `y = 2 u` (`u ∈ (0, 1)`,
`u² + 2 u - 1 ≠ 0`), vanishing of the linear inertia derivatives `I' = 0` and `I''' = 0` over `ℂ`
forces `a = 0 ∧ d = 0`. -/
theorem rect_linear_velocity_reduction {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) {a d : ℂ}
    (hI1 : (((1 - u ^ 2) ^ 2 : ℝ) : ℂ) * a + (((2 * u) ^ 2 : ℝ) : ℂ) * d = 0)
    (hI3 : (((1 - u ^ 2)⁻¹ : ℝ) : ℂ) * a + (((2 * u)⁻¹ : ℝ) : ℂ) * d +
      ((((1 - u ^ 2) ^ 2 : ℝ) : ℂ) * a + (((2 * u) ^ 2 : ℝ) : ℂ) * d) /
        (((1 + u ^ 2) ^ 3 : ℝ) : ℂ) = 0) :
    a = 0 ∧ d = 0 := by
  rw [hI1, zero_div, add_zero] at hI3
  let x : ℝ := 1 - u ^ 2
  let y : ℝ := 2 * u
  have hx_pos : 0 < x := by dsimp [x]; nlinarith [hu.1, hu.2]
  have hy_pos : 0 < y := by dsimp [y]; linarith [hu.1]
  have hxy_ne : x ≠ y := by
    intro hxy
    have : u ^ 2 + 2 * u - 1 = 0 := by dsimp [x, y] at hxy; linarith
    exact hnsq this
  have hcube_ne : x ^ 3 - y ^ 3 ≠ 0 := by
    have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hxy_ne) (by positivity)
  have hdet_c : (((x ^ 3 - y ^ 3 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcube_ne
  change ((x ^ 2 : ℝ) : ℂ) * a + ((y ^ 2 : ℝ) : ℂ) * d = 0 at hI1
  change ((x⁻¹ : ℝ) : ℂ) * a + ((y⁻¹ : ℝ) : ℂ) * d = 0 at hI3
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hI3_clr : (y : ℂ) * a + (x : ℂ) * d = 0 := by
    have hm := congrArg (fun z => (x : ℂ) * (y : ℂ) * z) hI3
    change (x : ℂ) * (y : ℂ) * (((x⁻¹ : ℝ) : ℂ) * a + ((y⁻¹ : ℝ) : ℂ) * d) =
      (x : ℂ) * (y : ℂ) * 0 at hm
    rw [mul_zero] at hm
    have h1 : (x : ℂ) * (y : ℂ) * (((x⁻¹ : ℝ) : ℂ) * a + ((y⁻¹ : ℝ) : ℂ) * d) =
        (y : ℂ) * a + (x : ℂ) * d := by
      push_cast; field_simp [hx_c, hy_c]
    rwa [h1] at hm
  have ha_mul : (((x ^ 3 - y ^ 3 : ℝ)) : ℂ) * a = 0 := by
    calc (((x ^ 3 - y ^ 3 : ℝ)) : ℂ) * a
        = (x : ℂ) * (((x ^ 2 : ℝ) : ℂ) * a + ((y ^ 2 : ℝ) : ℂ) * d) -
            ((y ^ 2 : ℝ) : ℂ) * ((y : ℂ) * a + (x : ℂ) * d) := by push_cast; ring
      _ = 0 := by rw [hI1, hI3_clr]; ring
  have hd_mul : (((x ^ 3 - y ^ 3 : ℝ)) : ℂ) * d = 0 := by
    calc (((x ^ 3 - y ^ 3 : ℝ)) : ℂ) * d
        = ((x ^ 2 : ℝ) : ℂ) * ((y : ℂ) * a + (x : ℂ) * d) -
            (y : ℂ) * (((x ^ 2 : ℝ) : ℂ) * a + ((y ^ 2 : ℝ) : ℂ) * d) := by push_cast; ring
      _ = 0 := by rw [hI1, hI3_clr]; ring
  exact ⟨(mul_eq_zero.mp ha_mul).resolve_left hdet_c,
         (mul_eq_zero.mp hd_mul).resolve_left hdet_c⟩

/-- Fifth-derivative branch split over `ℂ` (`saari_equal_mass.tex` L3012 & L3268):
At `a = d = 0`, `36 p q (b / y³ + c / x³) = 0` forces one of the three velocity branches
`p = 0`, `q = 0`, or `(1 - u²)³ b + (2 u)³ c = 0`. -/
theorem rect_fifth_deriv_branch_split {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {b c p q : ℂ}
    (hI5 : (36 : ℂ) * p * q *
      (b / (((2 * u) ^ 3 : ℝ) : ℂ) + c / (((1 - u ^ 2) ^ 3 : ℝ) : ℂ)) = 0) :
    p = 0 ∨ q = 0 ∨ (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * b + (((2 * u) ^ 3 : ℝ) : ℂ) * c = 0 := by
  have hx_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hy_pos : 0 < 2 * u := by linarith [hu.1]
  have hx3_c : (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hx_pos.ne')
  have hy3_c : (((2 * u) ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hy_pos.ne')
  rcases mul_eq_zero.mp hI5 with hpq0 | hlin0
  · rcases mul_eq_zero.mp hpq0 with h36p | hq
    · exact Or.inl ((mul_eq_zero.mp h36p).resolve_left (by norm_num))
    · exact Or.inr (Or.inl hq)
  · right; right
    have hm := congrArg (fun z => (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * (((2 * u) ^ 3 : ℝ) : ℂ) * z) hlin0
    change (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * (((2 * u) ^ 3 : ℝ) : ℂ) *
        (b / (((2 * u) ^ 3 : ℝ) : ℂ) + c / (((1 - u ^ 2) ^ 3 : ℝ) : ℂ)) =
      (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * (((2 * u) ^ 3 : ℝ) : ℂ) * 0 at hm
    rw [mul_zero] at hm
    have hclr : (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * (((2 * u) ^ 3 : ℝ) : ℂ) *
        (b / (((2 * u) ^ 3 : ℝ) : ℂ) + c / (((1 - u ^ 2) ^ 3 : ℝ) : ℂ)) =
        (((1 - u ^ 2) ^ 3 : ℝ) : ℂ) * b + (((2 * u) ^ 3 : ℝ) : ℂ) * c := by
      let X3 : ℂ := (((1 - u ^ 2) ^ 3 : ℝ) : ℂ)
      let Y3 : ℂ := (((2 * u) ^ 3 : ℝ) : ℂ)
      change X3 * Y3 * (b / Y3 + c / X3) = X3 * b + Y3 * c
      have hX3 : X3 ≠ 0 := hx3_c
      have hY3 : Y3 ≠ 0 := hy3_c
      field_simp [hX3, hY3]
    rwa [hclr] at hm

end Saari.EqualMass
