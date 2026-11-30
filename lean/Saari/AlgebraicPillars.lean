import Saari.DimensionZero

/-!
# Core Algebraic, Symplectic, Square, and Positive-Dimension Obstruction Pillars (`0 sorry`)

This file proves in Lean 4 (`0 sorry`) the key algebraic, geometric, symplectic, and local
obstruction theorems underlying the positive-dimension exclusions (`d = 3`, `d = 2`, `d = 1`)
and the exact square check across `manuscript/main.tex` and `saari_equal_mass.tex`:

1. **Planar Four-Body Gram Odd-Cubic Identity & Square Obstruction (`d = 3` / `d = 2`,
   `saari_equal_mass.tex` L878–892, L5334–5355):**
   - Exact Klein-four invariance and odd-cubic decomposition
     `planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ = planarGramEven(...) + (1/8) e₁ e₂ e₃`.
   - Exact vanishing `planarGramDet_of_complex_eq_zero` for all planar configurations `z : Fin 4 → ℂ`.
   - Algebraic square obstruction: on any partial-potential fiber `rⱼ + bⱼ = sⱼ`, `rⱼ bⱼ = sⱼ / Cⱼ`,
     planarity forces `∏ⱼ sⱼ(sⱼ - 4/Cⱼ) = (8 * P / (s₁ s₂ s₃))²` to be an explicit rational square.
2. **Exact Square Central Configuration, 4th-Derivative Sum-of-Squares Rigidity, and Stretching
   False Lead (`manuscript/main.tex` L234–268 `sec:square`, `verification/square_pilot.py`):**
   - Unit-mass square `±1, ±i` satisfies `Fᵢ = -λ qᵢ` with `λ = (1 + 2√2)/4`.
   - Exact sum-of-squares decomposition
     `I⁽⁴⁾ + λ I'' = 6 a² + 3√2 (b + c)² + (2 + 8√2)(p² + q²)` at `d = -a`, forcing rigid rotation
     velocities (`a = d = p = q = 0`, `c = -b`, `b² = λ`), while the hyperbolic stretch satisfies
     `I' = I'' = I''' = 0` yet `I⁽⁴⁾ = 6 λ > 0`.
3. **Symplectic 2D Isotropicity & Circular-Plane Bipartite Double-Cover Equal-Mass Forcing
   (`d = 2`, `manuscript/main.tex` L2678–2680 & L4101–4148 `sec:surface-forces-equal-masses`):**
   - Any alternating bilinear form on a 2D vector space with a nonzero kernel vector vanishes
     identically (proving isotropicity of any two-dimensional orbit surface tangent to `v_H`).
   - Exact `m`-weighted inner product formula on mass-centered subset indicators `e_S`,
     non-orthogonality of singletons to all 7 multi-edge boundary points, exact double-pair
     orthogonality equations `m₁ m₄ = m₂ m₃`, `m₁ m₃ = m₂ m₄`, `m₁ m₂ = m₃ m₄`, the `xor`-coloring
     disconnection proof on the 6-vertex conjugation double cover, and the deduction
     `m₀ = m₁ = m₂ = m₃` (`surface_divisor_forces_equal_masses`).
4. **Equal-Mass Curve (`d = 1`) 4th-Order Sign Contradiction & Finite-Triangle Leading Profiles
   (`manuscript/main.tex` L27387–27456 `sec:equal-mass-no-orbit-curve`,
   `saari_equal_mass.tex` L4280–4399):**
   - Exact sign contradiction `r₄ > 0` (from conservation of `I` and `U`) vs `r₄ < 0` (from the
     longer binary's order-4 Newton matrix) for all `θ ∈ (3/4, 1)`, `r_* > b_* > 0`, `T² < 0`.
   - Exact clearing identities `-q²(q⁶ + 8 q³ s² + 9 s⁴)` and `q(q³ + 8 s²)` for centered triples
     `z₁ + z₂ + z₃ = 0`, and the analytic exclusion `‖∑ λⱼ³‖/‖∑ λⱼ‖ > 2 > 9/7` ruling out `q = 0`.
-/

namespace Saari

open scoped BigOperators
open Finset

/-! ## 1. Planar Four-Body Gram Determinant & Square Obstruction -/

/-- Determinant of the `3×3` Gram matrix of `(q₂ - q₁, q₃ - q₁, q₄ - q₁)` expressed in terms of
the three complementary pair sums of squared distances `σⱼ = rⱼ² + bⱼ²` and differences
`eⱼ = rⱼ² - bⱼ²` (`12|34`, `13|24`, `14|23`). -/
def planarGramDet {K : Type*} [Field K] (σ₁ σ₂ σ₃ e₁ e₂ e₃ : K) : K :=
  let r₁sq := (σ₁ + e₁) / 2
  let b₁sq := (σ₁ - e₁) / 2
  let r₂sq := (σ₂ + e₂) / 2
  let b₂sq := (σ₂ - e₂) / 2
  let r₃sq := (σ₃ + e₃) / 2
  let b₃sq := (σ₃ - e₃) / 2
  let g₀₁ := (r₁sq + r₂sq - b₃sq) / 2
  let g₀₂ := (r₁sq + r₃sq - b₂sq) / 2
  let g₁₂ := (r₂sq + r₃sq - b₁sq) / 2
  r₁sq * (r₂sq * r₃sq - g₁₂ * g₁₂) -
    g₀₁ * (g₀₁ * r₃sq - g₁₂ * g₀₂) +
    g₀₂ * (g₀₁ * g₁₂ - r₂sq * g₀₂)

/-- Explicit polynomial in `(σ₁, σ₂, σ₃, E₁, E₂, E₃)` (where `Eⱼ = eⱼ²`) giving the even part of
`planarGramDet`. -/
def planarGramEven {K : Type*} [Field K] (σ₁ σ₂ σ₃ E₁ E₂ E₃ : K) : K :=
  (E₁ * (σ₁ - σ₂ - σ₃) + E₂ * (σ₂ - σ₁ - σ₃) + E₃ * (σ₃ - σ₁ - σ₂) -
    σ₁ ^ 3 - σ₂ ^ 3 - σ₃ ^ 3 +
    σ₁ ^ 2 * (σ₂ + σ₃) + σ₂ ^ 2 * (σ₁ + σ₃) + σ₃ ^ 2 * (σ₁ + σ₂) -
    2 * σ₁ * σ₂ * σ₃) / 16

/-- Double transpositions in the Klein four-group negate two of `(e₁, e₂, e₃)` and leave
`planarGramDet` strictly invariant (`saari_equal_mass.tex` L879–881, L5341–5344). -/
theorem planarGramDet_klein_four {K : Type*} [Field K] [CharZero K]
    (σ₁ σ₂ σ₃ e₁ e₂ e₃ : K) :
    planarGramDet σ₁ σ₂ σ₃ e₁ (-e₂) (-e₃) = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ ∧
    planarGramDet σ₁ σ₂ σ₃ (-e₁) e₂ (-e₃) = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ ∧
    planarGramDet σ₁ σ₂ σ₃ (-e₁) (-e₂) e₃ = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold planarGramDet; ring)

/-- Exact odd-cubic decomposition (`saari_equal_mass.tex` L5344–5348):
`planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ = planarGramEven σ₁ σ₂ σ₃ (e₁²) (e₂²) (e₃²) + (1/8) e₁ e₂ e₃`. -/
theorem planarGramDet_decomp {K : Type*} [Field K] [CharZero K]
    (σ₁ σ₂ σ₃ e₁ e₂ e₃ : K) :
    planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ =
      planarGramEven σ₁ σ₂ σ₃ (e₁ ^ 2) (e₂ ^ 2) (e₃ ^ 2) + (1 / 8 : K) * e₁ * e₂ * e₃ := by
  unfold planarGramDet planarGramEven
  ring

/-- For any four points `z : Fin 4 → ℂ` in the plane, `planarGramDet` evaluated on their
complementary sums and differences of squared mutual distances vanishes identically. -/
theorem planarGramDet_of_complex_eq_zero (z : Fin 4 → ℂ) :
    planarGramDet
      (‖z 1 - z 0‖ ^ 2 + ‖z 3 - z 2‖ ^ 2)
      (‖z 2 - z 0‖ ^ 2 + ‖z 3 - z 1‖ ^ 2)
      (‖z 3 - z 0‖ ^ 2 + ‖z 2 - z 1‖ ^ 2)
      (‖z 1 - z 0‖ ^ 2 - ‖z 3 - z 2‖ ^ 2)
      (‖z 2 - z 0‖ ^ 2 - ‖z 3 - z 1‖ ^ 2)
      (‖z 3 - z 0‖ ^ 2 - ‖z 2 - z 1‖ ^ 2) = 0 := by
  simp only [← dotC_self_eq_norm_sq]
  unfold planarGramDet dotC
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- **Planar Gram Square Obstruction (`saari_equal_mass.tex` L885–891 & L5349–5355):**
Whenever complementary distance pairs `(rⱼ, bⱼ)` satisfy `rⱼ + bⱼ = sⱼ`, `rⱼ * bⱼ = sⱼ / Cⱼ`,
and `s₁, s₂, s₃ ≠ 0`, vanishing of `planarGramDet` forces `∏_{j=1}^3 sⱼ (sⱼ - 4 / Cⱼ)` to be an
explicit rational square in `(s₁, s₂, s₃, C₁⁻¹, C₂⁻¹, C₃⁻¹)`. -/
theorem planarGram_square_obstruction {K : Type*} [Field K] [CharZero K]
    {r₁ b₁ r₂ b₂ r₃ b₃ s₁ s₂ s₃ C₁ C₂ C₃ : K}
    (hs₁ : r₁ + b₁ = s₁) (hs₂ : r₂ + b₂ = s₂) (hs₃ : r₃ + b₃ = s₃)
    (hp₁ : r₁ * b₁ = s₁ / C₁) (hp₂ : r₂ * b₂ = s₂ / C₂) (hp₃ : r₃ * b₃ = s₃ / C₃)
    (hs₁_ne : s₁ ≠ 0) (hs₂_ne : s₂ ≠ 0) (hs₃_ne : s₃ ≠ 0)
    (hgram : planarGramDet
      (r₁ ^ 2 + b₁ ^ 2) (r₂ ^ 2 + b₂ ^ 2) (r₃ ^ 2 + b₃ ^ 2)
      (r₁ ^ 2 - b₁ ^ 2) (r₂ ^ 2 - b₂ ^ 2) (r₃ ^ 2 - b₃ ^ 2) = 0) :
    (s₁ * (s₁ - 4 / C₁)) * (s₂ * (s₂ - 4 / C₂)) * (s₃ * (s₃ - 4 / C₃)) =
      (8 * planarGramEven
        (s₁ ^ 2 - 2 * (s₁ / C₁)) (s₂ ^ 2 - 2 * (s₂ / C₂)) (s₃ ^ 2 - 2 * (s₃ / C₃))
        (s₁ ^ 3 * (s₁ - 4 / C₁)) (s₂ ^ 3 * (s₂ - 4 / C₂)) (s₃ ^ 3 * (s₃ - 4 / C₃)) /
        (s₁ * s₂ * s₃)) ^ 2 := by
  rw [planarGramDet_decomp] at hgram
  have hσ₁ : r₁ ^ 2 + b₁ ^ 2 = s₁ ^ 2 - 2 * (s₁ / C₁) := by
    calc r₁ ^ 2 + b₁ ^ 2 = (r₁ + b₁) ^ 2 - 2 * (r₁ * b₁) := by ring
      _ = s₁ ^ 2 - 2 * (s₁ / C₁) := by rw [hs₁, hp₁]
  have hσ₂ : r₂ ^ 2 + b₂ ^ 2 = s₂ ^ 2 - 2 * (s₂ / C₂) := by
    calc r₂ ^ 2 + b₂ ^ 2 = (r₂ + b₂) ^ 2 - 2 * (r₂ * b₂) := by ring
      _ = s₂ ^ 2 - 2 * (s₂ / C₂) := by rw [hs₂, hp₂]
  have hσ₃ : r₃ ^ 2 + b₃ ^ 2 = s₃ ^ 2 - 2 * (s₃ / C₃) := by
    calc r₃ ^ 2 + b₃ ^ 2 = (r₃ + b₃) ^ 2 - 2 * (r₃ * b₃) := by ring
      _ = s₃ ^ 2 - 2 * (s₃ / C₃) := by rw [hs₃, hp₃]
  have he₁ : (r₁ ^ 2 - b₁ ^ 2) ^ 2 = s₁ ^ 3 * (s₁ - 4 / C₁) := by
    calc (r₁ ^ 2 - b₁ ^ 2) ^ 2 = (r₁ + b₁) ^ 2 * ((r₁ + b₁) ^ 2 - 4 * (r₁ * b₁)) := by ring
      _ = s₁ ^ 3 * (s₁ - 4 / C₁) := by rw [hs₁, hp₁]; ring
  have he₂ : (r₂ ^ 2 - b₂ ^ 2) ^ 2 = s₂ ^ 3 * (s₂ - 4 / C₂) := by
    calc (r₂ ^ 2 - b₂ ^ 2) ^ 2 = (r₂ + b₂) ^ 2 * ((r₂ + b₂) ^ 2 - 4 * (r₂ * b₂)) := by ring
      _ = s₂ ^ 3 * (s₂ - 4 / C₂) := by rw [hs₂, hp₂]; ring
  have he₃ : (r₃ ^ 2 - b₃ ^ 2) ^ 2 = s₃ ^ 3 * (s₃ - 4 / C₃) := by
    calc (r₃ ^ 2 - b₃ ^ 2) ^ 2 = (r₃ + b₃) ^ 2 * ((r₃ + b₃) ^ 2 - 4 * (r₃ * b₃)) := by ring
      _ = s₃ ^ 3 * (s₃ - 4 / C₃) := by rw [hs₃, hp₃]; ring
  rw [hσ₁, hσ₂, hσ₃, he₁, he₂, he₃] at hgram
  set P := planarGramEven
    (s₁ ^ 2 - 2 * (s₁ / C₁)) (s₂ ^ 2 - 2 * (s₂ / C₂)) (s₃ ^ 2 - 2 * (s₃ / C₃))
    (s₁ ^ 3 * (s₁ - 4 / C₁)) (s₂ ^ 3 * (s₂ - 4 / C₂)) (s₃ ^ 3 * (s₃ - 4 / C₃))
  have hprod : (r₁ ^ 2 - b₁ ^ 2) * (r₂ ^ 2 - b₂ ^ 2) * (r₃ ^ 2 - b₃ ^ 2) = -8 * P := by
    calc (r₁ ^ 2 - b₁ ^ 2) * (r₂ ^ 2 - b₂ ^ 2) * (r₃ ^ 2 - b₃ ^ 2)
      _ = 8 * (P + (1 / 8 : K) * (r₁ ^ 2 - b₁ ^ 2) * (r₂ ^ 2 - b₂ ^ 2) * (r₃ ^ 2 - b₃ ^ 2)) -
          8 * P := by ring
      _ = 8 * 0 - 8 * P := by rw [hgram]
      _ = -8 * P := by ring
  have hclear : (s₁ * s₂ * s₃) ^ 2 *
      ((s₁ * (s₁ - 4 / C₁)) * (s₂ * (s₂ - 4 / C₂)) * (s₃ * (s₃ - 4 / C₃))) =
      (8 * P) ^ 2 := by
    calc (s₁ * s₂ * s₃) ^ 2 *
          ((s₁ * (s₁ - 4 / C₁)) * (s₂ * (s₂ - 4 / C₂)) * (s₃ * (s₃ - 4 / C₃)))
      _ = (s₁ ^ 3 * (s₁ - 4 / C₁)) * (s₂ ^ 3 * (s₂ - 4 / C₂)) * (s₃ ^ 3 * (s₃ - 4 / C₃)) := by
          ring
      _ = (r₁ ^ 2 - b₁ ^ 2) ^ 2 * (r₂ ^ 2 - b₂ ^ 2) ^ 2 * (r₃ ^ 2 - b₃ ^ 2) ^ 2 := by
          rw [← he₁, ← he₂, ← he₃]
      _ = ((r₁ ^ 2 - b₁ ^ 2) * (r₂ ^ 2 - b₂ ^ 2) * (r₃ ^ 2 - b₃ ^ 2)) ^ 2 := by ring
      _ = (-8 * P) ^ 2 := by rw [hprod]
      _ = (8 * P) ^ 2 := by ring
  have hs123_ne : s₁ * s₂ * s₃ ≠ 0 := mul_ne_zero (mul_ne_zero hs₁_ne hs₂_ne) hs₃_ne
  apply mul_left_cancel₀ (pow_ne_zero 2 hs123_ne)
  rw [hclear]
  field_simp [hs123_ne]

/-! ## 2. Exact Equal-Mass Square Central Configuration & 4th-Order Rigidity -/

/-- Canonical centered unit-radius square configuration `(1, -1, i, -i)` in `ℂ`. -/
def squareConfig : Fin 4 → ℂ :=
  ![1, -1, Complex.I, -Complex.I]

/-- Central-configuration multiplier `λ = (1 + 2√2)/4` for the unit-mass square (`G = 1`). -/
noncomputable def squareLambda : ℝ :=
  (1 + 2 * Real.sqrt 2) / 4

lemma squareLambda_pos : 0 < squareLambda := by
  unfold squareLambda
  positivity

/-- General centered planar velocity assignment `vᵢ = A qᵢ + εᵢ w` at the square
(`manuscript/main.tex` L240–246). -/
def squareVel (a b c d p q : ℝ) : Fin 4 → ℂ :=
  ![⟨a + p, c + q⟩, ⟨-a + p, -c + q⟩, ⟨b - p, d - q⟩, ⟨-b - p, -d - q⟩]

theorem squareVel_centered (a b c d p q : ℝ) :
    centerOfMassC (fun _ => (1 : ℝ)) (squareVel a b c d p q) = 0 := by
  have hsum : (∑ i : Fin 4, (1 : ℂ) * squareVel a b c d p q i) = 0 := by
    rw [Fin.sum_univ_four]
    unfold squareVel
    apply Complex.ext <;> simp <;> ring
  unfold centerOfMassC
  simp only [Complex.ofReal_one]
  rw [hsum, mul_zero]

private lemma norm_complex_eq_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : z.re ^ 2 + z.im ^ 2 = r ^ 2) : ‖z‖ = r := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_sq hr]

private lemma inv_sqrt2_cube : (1 : ℝ) / (Real.sqrt 2) ^ 3 = Real.sqrt 2 / 4 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsq]
  rw [hcube]
  field_simp [hs2]
  linarith [hsq]

/-- **Square Central Configuration Theorem (`manuscript/main.tex` L237–239):**
At `squareConfig = (1, -1, i, -i)` with unit masses and `G = 1`, every body satisfies
`newtonianAccelC 1 (fun _ => 1) squareConfig i = -λ * squareConfig i` with `λ = (1 + 2√2)/4`. -/
theorem square_central_configuration (i : Fin 4) :
    newtonianAccelC 1 (fun _ => (1 : ℝ)) squareConfig i =
      -((squareLambda : ℂ) * squareConfig i) := by
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn01 : ‖squareConfig 1 - squareConfig 0‖ = 2 :=
    norm_complex_eq_of_sq (by norm_num) (by simp [squareConfig]; norm_num)
  have hn10 : ‖squareConfig 0 - squareConfig 1‖ = 2 :=
    norm_complex_eq_of_sq (by norm_num) (by simp [squareConfig]; norm_num)
  have hn23 : ‖squareConfig 3 - squareConfig 2‖ = 2 :=
    norm_complex_eq_of_sq (by norm_num) (by simp [squareConfig]; norm_num)
  have hn32 : ‖squareConfig 2 - squareConfig 3‖ = 2 :=
    norm_complex_eq_of_sq (by norm_num) (by simp [squareConfig]; norm_num)
  have hn02 : ‖squareConfig 2 - squareConfig 0‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn20 : ‖squareConfig 0 - squareConfig 2‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn03 : ‖squareConfig 3 - squareConfig 0‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn30 : ‖squareConfig 0 - squareConfig 3‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn12 : ‖squareConfig 2 - squareConfig 1‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn21 : ‖squareConfig 1 - squareConfig 2‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn13 : ‖squareConfig 3 - squareConfig 1‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have hn31 : ‖squareConfig 1 - squareConfig 3‖ = Real.sqrt 2 :=
    norm_complex_eq_of_sq hs2_nn (by rw [hs2_sq]; simp [squareConfig]; norm_num)
  have h_inv8 : (1 : ℝ) / (2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  unfold newtonianAccelC squareLambda
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl | rfl
  · have herase : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [herase]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn01, hn02, hn03, inv_sqrt2_cube, h_inv8, Complex.ofReal_one, one_mul]
    unfold squareConfig
    apply Complex.ext <;> (simp; try ring)
  · have herase : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [herase]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn10, hn12, hn13, inv_sqrt2_cube, h_inv8, Complex.ofReal_one, one_mul]
    unfold squareConfig
    apply Complex.ext <;> (simp; try ring)
  · have herase : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [herase]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn20, hn21, hn23, inv_sqrt2_cube, h_inv8, Complex.ofReal_one, one_mul]
    unfold squareConfig
    apply Complex.ext <;> (simp; try ring)
  · have herase : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [herase]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn30, hn31, hn32, inv_sqrt2_cube, h_inv8, Complex.ofReal_one, one_mul]
    unfold squareConfig
    apply Complex.ext <;> (simp; try ring)

/-- First four derivatives `I', I'', I''', I⁽⁴⁾` of `I(t)` at the unit-mass square in terms of
`(a, b, c, d, p, q)` (`manuscript/main.tex` L248–257, `verification/square_pilot.py`). -/
def squareI1 (a _ _ d _ _ : ℝ) : ℝ :=
  4 * (a + d)

noncomputable def squareI2 (a b c d p q : ℝ) : ℝ :=
  4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 8 * (p ^ 2 + q ^ 2) - (2 + 4 * Real.sqrt 2)

noncomputable def squareI3 (a _ _ d _ _ : ℝ) : ℝ :=
  -(1 + 2 * Real.sqrt 2) * (a + d)

noncomputable def squareI4 (a b c d p q : ℝ) : ℝ :=
  2 * a ^ 2 - b ^ 2 - c ^ 2 + 2 * d ^ 2 + 9 / 2 +
    Real.sqrt 2 * (a ^ 2 + 6 * a * d + b ^ 2 + 6 * b * c + c ^ 2 + d ^ 2 +
      4 * p ^ 2 + 4 * q ^ 2 + 2)

lemma squareConfig_injective : Function.Injective squareConfig := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> try rfl
  all_goals
    exfalso
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    simp [squareConfig] at hre him
    try linarith

/-- Verify `squareI1` and `squareI2` agree with the mechanical Lagrange–Jacobi expressions
`2 ∑ᵢ ⟨qᵢ, vᵢ⟩` and `4 T(v) - 2 U(q)` at `squareConfig`. -/
theorem squareI1_I2_eq_mechanical (a b c d p q : ℝ) :
    2 * (∑ i : Fin 4, dotC (squareConfig i) (squareVel a b c d p q i)) =
      squareI1 a b c d p q ∧
    4 * kineticEnergyC (fun _ => (1 : ℝ)) (squareVel a b c d p q) -
      2 * potentialEnergyC 1 (fun _ => (1 : ℝ)) squareConfig =
      squareI2 a b c d p q := by
  constructor
  · unfold squareI1 squareConfig squareVel dotC
    rw [Fin.sum_univ_four]
    simp; ring
  · have hT : 4 * kineticEnergyC (fun _ => (1 : ℝ)) (squareVel a b c d p q) =
        4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 8 * (p ^ 2 + q ^ 2) := by
      unfold kineticEnergyC squareVel
      simp only [← dotC_self_eq_norm_sq, dotC]
      rw [Fin.sum_univ_four]
      simp; ring
    have hU : 2 * potentialEnergyC 1 (fun _ => (1 : ℝ)) squareConfig =
        2 + 4 * Real.sqrt 2 := by
      have heu := euler_virial_pairing 1 (fun _ => (1 : ℝ)) squareConfig squareConfig_injective
      have hlhs : (∑ i : Fin 4, (1 : ℝ) *
          dotC (squareConfig i) (newtonianAccelC 1 (fun _ => (1 : ℝ)) squareConfig i)) =
          -(1 + 2 * Real.sqrt 2) := by
        simp_rw [square_central_configuration]
        unfold squareConfig squareLambda dotC
        rw [Fin.sum_univ_four]
        simp; ring
      linarith
    unfold squareI2
    linarith

/-- **Exact Sum-of-Squares Decomposition at the Square (`manuscript/main.tex` L250–253):**
Setting `d = -a` (from `I' = 0`), `I''' = 0` and
`I⁽⁴⁾ + λ I'' = 6 a² + 3√2 (b + c)² + (2 + 8√2)(p² + q²)`. -/
theorem square_fourth_plus_lambda_second_sos (a b c p q : ℝ) :
    squareI3 a b c (-a) p q = 0 ∧
    squareI4 a b c (-a) p q + squareLambda * squareI2 a b c (-a) p q =
      6 * a ^ 2 + 3 * Real.sqrt 2 * (b + c) ^ 2 + (2 + 8 * Real.sqrt 2) * (p ^ 2 + q ^ 2) := by
  constructor
  · unfold squareI3; ring
  · unfold squareI4 squareI2 squareLambda
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc 2 * a ^ 2 - b ^ 2 - c ^ 2 + 2 * (-a) ^ 2 + 9 / 2 +
          Real.sqrt 2 * (a ^ 2 + 6 * a * (-a) + b ^ 2 + 6 * b * c + c ^ 2 + (-a) ^ 2 +
            4 * p ^ 2 + 4 * q ^ 2 + 2) +
          (1 + 2 * Real.sqrt 2) / 4 *
            (4 * (a ^ 2 + b ^ 2 + c ^ 2 + (-a) ^ 2) + 8 * (p ^ 2 + q ^ 2) -
              (2 + 4 * Real.sqrt 2))
      _ = 6 * a ^ 2 + 3 * Real.sqrt 2 * (b + c) ^ 2 +
            (2 + 8 * Real.sqrt 2) * (p ^ 2 + q ^ 2) +
            2 * (2 - Real.sqrt 2 ^ 2) := by ring
      _ = 6 * a ^ 2 + 3 * Real.sqrt 2 * (b + c) ^ 2 +
            (2 + 8 * Real.sqrt 2) * (p ^ 2 + q ^ 2) := by rw [hsq]; ring

/-- **4th-Order Velocity Rigidity at the Square (`manuscript/main.tex` L254–258):**
A centered velocity at the unit-mass square satisfies `I' = I'' = I⁽⁴⁾ = 0` if and only if
`a = d = p = q = 0`, `c = -b`, and `b² = λ` (pure rigid rotation at angular speed `±√λ`). -/
theorem square_jet_rigidity (a b c d p q : ℝ) :
    (squareI1 a b c d p q = 0 ∧ squareI2 a b c d p q = 0 ∧ squareI4 a b c d p q = 0) ↔
      (a = 0 ∧ d = 0 ∧ p = 0 ∧ q = 0 ∧ c = -b ∧ b ^ 2 = squareLambda) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨h1, h2, h4⟩
    have hd : d = -a := by unfold squareI1 at h1; linarith
    subst hd
    have hsos := (square_fourth_plus_lambda_second_sos a b c p q).2
    rw [h4, h2, mul_zero, add_zero] at hsos
    have hc1 : 0 ≤ 6 * a ^ 2 := by positivity
    have hc2 : 0 ≤ 3 * Real.sqrt 2 * (b + c) ^ 2 := by positivity
    have hc3 : 0 ≤ (2 + 8 * Real.sqrt 2) * (p ^ 2 + q ^ 2) := by positivity
    have ha2 : a ^ 2 = 0 := by nlinarith
    have ha : a = 0 := sq_eq_zero_iff.mp ha2
    have hbc0 : b + c = 0 := by
      have h0 : 3 * Real.sqrt 2 * (b + c) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
    have hc_eq : c = -b := by linarith
    have hpq0 : p ^ 2 + q ^ 2 = 0 := by
      have h0 : (2 + 8 * Real.sqrt 2) * (p ^ 2 + q ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hp : p = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p, sq_nonneg q])
    have hq : q = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p, sq_nonneg q])
    have hb2 : b ^ 2 = squareLambda := by
      unfold squareI2 at h2
      unfold squareLambda
      rw [ha, hc_eq, hp, hq] at h2
      linarith
    exact ⟨ha, by simp [ha], hp, hq, hc_eq, hb2⟩
  · rintro ⟨rfl, hd0, rfl, rfl, rfl, hb2⟩
    subst hd0
    have h1 : squareI1 0 b (-b) 0 0 0 = 0 := by unfold squareI1; ring
    have h2 : squareI2 0 b (-b) 0 0 0 = 0 := by
      unfold squareI2
      have hbl : b ^ 2 = (1 + 2 * Real.sqrt 2) / 4 := hb2
      linarith [show (-b) ^ 2 = b ^ 2 by ring]
    have hsos := (square_fourth_plus_lambda_second_sos 0 b (-b) 0 0).2
    simp only [neg_zero, add_neg_cancel] at hsos
    rw [h2] at hsos
    exact ⟨h1, h2, by linarith⟩

/-- **Stretching Square Counterexample (`manuscript/main.tex` L263–268):**
At `A = √λ diag(1, -1)` and `w = 0`, `I' = I'' = I''' = 0`, yet `I⁽⁴⁾ = 6 λ > 0`. -/
theorem square_stretching_false_lead :
    let ω := Real.sqrt squareLambda
    squareI1 ω 0 0 (-ω) 0 0 = 0 ∧
    squareI2 ω 0 0 (-ω) 0 0 = 0 ∧
    squareI3 ω 0 0 (-ω) 0 0 = 0 ∧
    squareI4 ω 0 0 (-ω) 0 0 = 6 * squareLambda ∧
    0 < squareI4 ω 0 0 (-ω) 0 0 := by
  intro ω
  have hω2 : ω ^ 2 = squareLambda := Real.sq_sqrt squareLambda_pos.le
  have h1 : squareI1 ω 0 0 (-ω) 0 0 = 0 := by unfold squareI1; ring
  have h2 : squareI2 ω 0 0 (-ω) 0 0 = 0 := by
    unfold squareI2
    have h_neg : (-ω) ^ 2 = ω ^ 2 := by ring
    rw [h_neg, hω2]
    unfold squareLambda
    ring
  rcases square_fourth_plus_lambda_second_sos ω 0 0 0 0 with ⟨h3, hsos⟩
  rw [h2] at hsos
  have h4 : squareI4 ω 0 0 (-ω) 0 0 = 6 * squareLambda := by linarith [hω2]
  exact ⟨h1, h2, h3, h4, by rw [h4]; exact mul_pos (by norm_num) squareLambda_pos⟩

/-! ## 3. Symplectic 2D Isotropicity & Bipartite Double-Cover Equal-Mass Theorem -/

/-- **2D Skew-Symmetric Radical Vanishing (`manuscript/main.tex` L2678–2680):**
Any alternating bilinear form `ω` on a 2D `K`-vector space `Fin 2 → K` whose radical contains a
nonzero vector `u` (`u 0 ≠ 0 ∨ u 1 ≠ 0` and `∀ v, ω u v = 0`) vanishes identically. -/
theorem skewSymmetric_2D_eq_zero_of_kernel {K : Type*} [Field K]
    (ω : (Fin 2 → K) → (Fin 2 → K) → K)
    (hadd_l : ∀ x y z, ω (x + y) z = ω x z + ω y z)
    (hsmul_l : ∀ (c : K) x z, ω (c • x) z = c * ω x z)
    (hadd_r : ∀ x y z, ω x (y + z) = ω x y + ω x z)
    (hsmul_r : ∀ (c : K) x y, ω x (c • y) = c * ω x y)
    (halt : ∀ v, ω v v = 0)
    {u : Fin 2 → K} (hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0) (hu_ker : ∀ v, ω u v = 0) :
    ∀ x y, ω x y = 0 := by
  let e₀ : Fin 2 → K := ![1, 0]
  let e₁ : Fin 2 → K := ![0, 1]
  have hdecomp : ∀ x : Fin 2 → K, x = x 0 • e₀ + x 1 • e₁ := by
    intro x; ext i; fin_cases i <;> simp [e₀, e₁]
  have hskew : ω e₁ e₀ = -ω e₀ e₁ := by
    have h0 := halt (e₀ + e₁)
    rw [hadd_l, hadd_r, hadd_r, halt e₀, halt e₁] at h0
    linear_combination h0
  have hexpand : ∀ x y : Fin 2 → K, ω x y = (x 0 * y 1 - x 1 * y 0) * ω e₀ e₁ := by
    intro x y
    conv_lhs => rw [hdecomp x, hdecomp y]
    rw [hadd_l, hadd_r, hadd_r,
        hsmul_l, hsmul_l, hsmul_l, hsmul_l,
        hsmul_r, hsmul_r, hsmul_r, hsmul_r,
        halt e₀, halt e₁, hskew]
    ring
  have he₀₁ : ω e₀ e₁ = 0 := by
    rcases hu_nz with h0 | h1
    · have hk := hu_ker e₁
      rw [hexpand] at hk
      simp only [e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, sub_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left h0
    · have hk := hu_ker e₀
      rw [hexpand] at hk
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, zero_sub, neg_mul] at hk
      exact (mul_eq_zero.mp (neg_eq_zero.mp hk)).resolve_left h1
  intro x y
  rw [hexpand x y, he₀₁, mul_zero]

/-- Mass-centered indicator `e_S = 1_S - m(S) / M` of a label subset `S ⊆ Fin 4`
(`manuscript/main.tex` L4107). -/
noncomputable def massCenteredInd (m : Fin 4 → ℝ) (S : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  (if i ∈ S then 1 else 0) - (∑ j ∈ S, m j) / totalMass m

/-- Mass-weighted bilinear pairing `⟨u, v⟩_m = ∑ᵢ mᵢ uᵢ vᵢ` on `Fin 4 → ℝ`. -/
def massInner (m : Fin 4 → ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i, m i * u i * v i

/-- Exact pairing formula (`manuscript/main.tex` L4115):
`⟨e_S, e_T⟩_m = m(S ∩ T) - m(S) m(T) / M`. -/
theorem massInner_ind_eq {m : Fin 4 → ℝ} (hM : totalMass m ≠ 0) (S T : Finset (Fin 4)) :
    massInner m (massCenteredInd m S) (massCenteredInd m T) =
      (∑ i ∈ S ∩ T, m i) - (∑ i ∈ S, m i) * (∑ i ∈ T, m i) / totalMass m := by
  unfold massInner massCenteredInd
  set mS := ∑ j ∈ S, m j
  set mT := ∑ j ∈ T, m j
  set M := totalMass m
  have h1 : ∀ i : Fin 4,
      m i * ((if i ∈ S then 1 else 0) - mS / M) * ((if i ∈ T then 1 else 0) - mT / M) =
      (if i ∈ S ∩ T then m i else 0) -
        (mT / M) * (if i ∈ S then m i else 0) -
        (mS / M) * (if i ∈ T then m i else 0) +
        (mS * mT / M ^ 2) * m i := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [hs, ht, mem_inter] <;> field_simp [hM] <;> ring
  simp_rw [h1]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum]
  have hsum_inter : (∑ x : Fin 4, if x ∈ S ∩ T then m x else 0) = ∑ i ∈ S ∩ T, m i := by
    rw [← sum_filter]; congr 1; ext x; simp
  have hsum_S : (∑ x : Fin 4, if x ∈ S then m x else 0) = mS := by
    dsimp [mS]; rw [← sum_filter]; congr 1; ext x; simp
  have hsum_T : (∑ x : Fin 4, if x ∈ T then m x else 0) = mT := by
    dsimp [mT]; rw [← sum_filter]; congr 1; ext x; simp
  have hsum_M : (∑ x : Fin 4, m x) = M := rfl
  rw [hsum_inter, hsum_S, hsum_T, hsum_M]
  field_simp [hM]
  ring

/-- **Singleton Non-Orthogonality (`manuscript/main.tex` L4123–4125):**
For positive masses `mᵢ > 0`, no singleton representative `e_{i}` is `m`-orthogonal to any
nonempty proper subset representative `e_T` (`∅ ⊂ T ⊂ Fin 4`, covering all 7 circular multi-edge
points). -/
theorem singleton_ind_not_orthogonal {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    (i : Fin 4) {T : Finset (Fin 4)} (hT_ne : T.Nonempty) (hT_lt : T ≠ univ) :
    massInner m (massCenteredInd m {i}) (massCenteredInd m T) ≠ 0 := by
  have hM_pos : 0 < totalMass m := totalMass_pos hm
  rw [massInner_ind_eq hM_pos.ne']
  rw [sum_singleton]
  have hmT_pos : 0 < ∑ j ∈ T, m j := sum_pos (fun j _ => hm j) hT_ne
  have hex_compl : ∃ k : Fin 4, k ∉ T := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    apply hT_lt
    ext k; simp [hall k]
  rcases hex_compl with ⟨k, hk⟩
  have hmT_lt_M : (∑ j ∈ T, m j) < totalMass m := by
    unfold totalMass
    have hsub : T ⊆ univ.erase k := fun x hx =>
      mem_erase.mpr ⟨fun hxk => hk (hxk ▸ hx), mem_univ x⟩
    have hle : (∑ j ∈ T, m j) ≤ ∑ j ∈ univ.erase k, m j :=
      sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hm j).le
    have hadd := sum_erase_add univ m (mem_univ k)
    linarith [hm k]
  by_cases hi : i ∈ T
  · have hinter : ({i} ∩ T : Finset (Fin 4)) = {i} := by
      ext x; simp [hi]
    rw [hinter, sum_singleton]
    have hpos : 0 < m i - m i * (∑ j ∈ T, m j) / totalMass m := by
      have hfac : m i - m i * (∑ j ∈ T, m j) / totalMass m =
          m i * (totalMass m - ∑ j ∈ T, m j) / totalMass m := by
        field_simp [hM_pos.ne']
      rw [hfac]
      exact div_pos (mul_pos (hm i) (sub_pos.mpr hmT_lt_M)) hM_pos
    exact hpos.ne'
  · have hinter : ({i} ∩ T : Finset (Fin 4)) = ∅ := by
      ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hi
    rw [hinter, sum_empty, zero_sub, neg_ne_zero]
    exact (div_pos (mul_pos (hm i) hmT_pos) hM_pos).ne'

/-- Representatives of the three double-pair partitions `12|34`, `13|24`, `14|23` of `Fin 4`. -/
def doublePairSet : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}

/-- Exact double-pair `m`-orthogonality equations (`manuscript/main.tex` L4138–4140):
- `⟨e_{12}, e_{13}⟩_m = 0 ↔ m₀ m₃ = m₁ m₂`
- `⟨e_{12}, e_{14}⟩_m = 0 ↔ m₀ m₂ = m₁ m₃`
- `⟨e_{13}, e_{14}⟩_m = 0 ↔ m₀ m₁ = m₂ m₃`. -/
theorem doublePair_orthog_iff {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    (massInner m (massCenteredInd m (doublePairSet 0))
        (massCenteredInd m (doublePairSet 1)) = 0 ↔ m 0 * m 3 = m 1 * m 2) ∧
    (massInner m (massCenteredInd m (doublePairSet 0))
        (massCenteredInd m (doublePairSet 2)) = 0 ↔ m 0 * m 2 = m 1 * m 3) ∧
    (massInner m (massCenteredInd m (doublePairSet 1))
        (massCenteredInd m (doublePairSet 2)) = 0 ↔ m 0 * m 1 = m 2 * m 3) := by
  have hM_ne : totalMass m ≠ 0 := (totalMass_pos hm).ne'
  have hM_def : totalMass m = m 0 + m 1 + m 2 + m 3 := by
    unfold totalMass; rw [Fin.sum_univ_four]
  have hi01 : doublePairSet 0 ∩ doublePairSet 1 = ({0} : Finset (Fin 4)) := by decide
  have hi02 : doublePairSet 0 ∩ doublePairSet 2 = ({0} : Finset (Fin 4)) := by decide
  have hi12 : doublePairSet 1 ∩ doublePairSet 2 = ({0} : Finset (Fin 4)) := by decide
  have hs0 : (∑ j ∈ doublePairSet 0, m j) = m 0 + m 1 := by simp [doublePairSet]
  have hs1 : (∑ j ∈ doublePairSet 1, m j) = m 0 + m 2 := by simp [doublePairSet]
  have hs2 : (∑ j ∈ doublePairSet 2, m j) = m 0 + m 3 := by simp [doublePairSet]
  refine ⟨?_, ?_, ?_⟩
  · rw [massInner_ind_eq hM_ne, hi01, sum_singleton, hs0, hs1]
    have hcalc : m 0 - (m 0 + m 1) * (m 0 + m 2) / totalMass m =
        (m 0 * m 3 - m 1 * m 2) / totalMass m := by
      field_simp [hM_ne]; rw [hM_def]; ring
    rw [hcalc, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hM_ne, fun h => Or.inl h⟩
  · rw [massInner_ind_eq hM_ne, hi02, sum_singleton, hs0, hs2]
    have hcalc : m 0 - (m 0 + m 1) * (m 0 + m 3) / totalMass m =
        (m 0 * m 2 - m 1 * m 3) / totalMass m := by
      field_simp [hM_ne]; rw [hM_def]; ring
    rw [hcalc, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hM_ne, fun h => Or.inl h⟩
  · rw [massInner_ind_eq hM_ne, hi12, sum_singleton, hs1, hs2]
    have hcalc : m 0 - (m 0 + m 2) * (m 0 + m 3) / totalMass m =
        (m 0 * m 1 - m 2 * m 3) / totalMass m := by
      field_simp [hM_ne]; rw [hM_def]; ring
    rw [hcalc, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hM_ne, fun h => Or.inl h⟩

/-- Adjacency on the 6-vertex conjugation double cover `Bool × Fin 3`: an edge joins opposite
planes (`x.1 ≠ y.1`) at distinct orthogonal double-pair types (`adj x.2 y.2`). -/
def doubleCoverAdj (adj : Fin 3 → Fin 3 → Prop) (x y : Bool × Fin 3) : Prop :=
  x.1 ≠ y.1 ∧ adj x.2 y.2

/-- **Bipartite Double-Cover Disconnection Lemma (`manuscript/main.tex` L4126–4136):**
If a symmetric irreflexive relation `adj` on `Fin 3` fails to hold on all three pairs, then on
the conjugation double cover `Bool × Fin 3` no element `(b, t)` can be connected by a path of
`doubleCoverAdj adj` edges to its conjugate `(!b, t)`. -/
theorem bipartite_double_cover_no_conjugate_path
    {adj : Fin 3 → Fin 3 → Prop}
    (hsym : ∀ a b, adj a b → adj b a)
    (hirr : ∀ a, ¬ adj a a)
    (hnotall : ¬ (adj 0 1 ∧ adj 0 2 ∧ adj 1 2))
    (x : Bool × Fin 3) :
    ¬ Relation.ReflTransGen (doubleCoverAdj adj) x (!x.1, x.2) := by
  have hex_col : ∃ col : Fin 3 → Bool, ∀ a b, adj a b → col a ≠ col b := by
    by_cases h01 : adj 0 1
    · by_cases h02 : adj 0 2
      · have h12 : ¬ adj 1 2 := fun h12 => hnotall ⟨h01, h02, h12⟩
        refine ⟨![true, false, false], fun a b hab => ?_⟩
        fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
        · exact False.elim (hirr 0 hab)
        · decide
        · decide
        · decide
        · exact False.elim (hirr 1 hab)
        · exact False.elim (h12 hab)
        · decide
        · exact False.elim (h12 (hsym _ _ hab))
        · exact False.elim (hirr 2 hab)
      · refine ⟨![false, true, false], fun a b hab => ?_⟩
        fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
        · exact False.elim (hirr 0 hab)
        · decide
        · exact False.elim (h02 hab)
        · decide
        · exact False.elim (hirr 1 hab)
        · decide
        · exact False.elim (h02 (hsym _ _ hab))
        · decide
        · exact False.elim (hirr 2 hab)
    · refine ⟨![false, false, true], fun a b hab => ?_⟩
      fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
      · exact False.elim (hirr 0 hab)
      · exact False.elim (h01 hab)
      · decide
      · exact False.elim (h01 (hsym _ _ hab))
      · exact False.elim (hirr 1 hab)
      · decide
      · decide
      · decide
      · exact False.elim (hirr 2 hab)
  rcases hex_col with ⟨col, hcol⟩
  let liftCol : Bool × Fin 3 → Bool := fun p => xor p.1 (col p.2)
  have hconst_step : ∀ u v, doubleCoverAdj adj u v → liftCol u = liftCol v := by
    rintro ⟨bu, tu⟩ ⟨bv, tv⟩ ⟨hb, ht⟩
    dsimp only at hb ht
    have hc : col tu ≠ col tv := hcol tu tv ht
    dsimp only [liftCol]
    generalize hcu : col tu = cu at hc ⊢
    generalize hcv : col tv = cv at hc ⊢
    cases bu <;> cases bv <;> cases cu <;> cases cv <;> simp_all
  have hconst_path : ∀ u v, Relation.ReflTransGen (doubleCoverAdj adj) u v →
      liftCol u = liftCol v := by
    intro u v hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hconst_step _ _ hstep)
  intro hpath
  have heq := hconst_path x (!x.1, x.2) hpath
  dsimp only [liftCol] at heq
  cases x.1 <;> cases col x.2 <;> simp at heq

/-- **Surface Pairing Divisor Forces Equal Masses (`manuscript/main.tex` L4137–4143):**
For positive masses `m : Fin 4 → ℝ`, if a nonempty conjugation-invariant subset `D ⊆ Bool × Fin 3`
of the double-pair pairing groups is connected via `m`-orthogonal incidences across opposite
circular planes, then `m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3`. -/
theorem surface_divisor_forces_equal_masses {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (Bool × Fin 3)}
    (hne : D.Nonempty)
    (hconj : ∀ x ∈ D, (!x.1, x.2) ∈ D)
    (hconn : ∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
      (doubleCoverAdj (fun a b => a ≠ b ∧
        massInner m (massCenteredInd m (doublePairSet a))
          (massCenteredInd m (doublePairSet b)) = 0)) x y) :
    m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3 := by
  let adj : Fin 3 → Fin 3 → Prop := fun a b =>
    a ≠ b ∧ massInner m (massCenteredInd m (doublePairSet a))
      (massCenteredInd m (doublePairSet b)) = 0
  have hsym : ∀ a b, adj a b → adj b a := by
    intro a b ⟨hab, ho⟩
    refine ⟨hab.symm, ?_⟩
    unfold massInner at ho ⊢
    rw [← ho]
    refine sum_congr rfl fun i _ => by ring
  have hirr : ∀ a, ¬ adj a a := fun a ⟨h, _⟩ => h rfl
  have hall : adj 0 1 ∧ adj 0 2 ∧ adj 1 2 := by
    by_contra hnotall
    rcases hne with ⟨x₀, hx₀⟩
    exact bipartite_double_cover_no_conjugate_path hsym hirr hnotall x₀
      (hconn x₀ hx₀ (!x₀.1, x₀.2) (hconj x₀ hx₀))
  rcases doublePair_orthog_iff hm with ⟨hp01, hp02, hp12⟩
  have heq1 : m 0 * m 3 = m 1 * m 2 := hp01.mp hall.1.2
  have heq2 : m 0 * m 2 = m 1 * m 3 := hp02.mp hall.2.1.2
  have heq3 : m 0 * m 1 = m 2 * m 3 := hp12.mp hall.2.2.2
  have hm0 : 0 < m 0 := hm 0
  have hm1 : 0 < m 1 := hm 1
  have hm2 : 0 < m 2 := hm 2
  have hm3 : 0 < m 3 := hm 3
  have h01_sq : m 0 ^ 2 = m 1 ^ 2 := by
    have hmul : (m 0 * m 3) * (m 0 * m 2) = (m 1 * m 2) * (m 1 * m 3) := by
      rw [heq1, heq2]
    have h23 : m 2 * m 3 ≠ 0 := (mul_pos hm2 hm3).ne'
    exact mul_right_cancel₀ h23 (by linear_combination hmul)
  have h01 : m 0 = m 1 := by nlinarith
  have h23_eq : m 2 = m 3 := by
    have h1 : m 0 * m 3 = m 0 * m 2 := by rw [heq1, ← h01]
    exact (mul_left_cancel₀ hm0.ne' h1).symm
  have h12_sq : m 1 ^ 2 = m 2 ^ 2 := by
    rw [h01, ← h23_eq] at heq3
    linear_combination heq3
  have h12 : m 1 = m 2 := by nlinarith
  exact ⟨h01, h12, h23_eq⟩

/-! ## 4. Equal-Mass Curve (`d = 1`) Sign Contradiction & Finite-Triangle Profiles -/

/-- **Equal-Mass `d = 1` Coincident-Center 4th-Order Sign Contradiction
(`manuscript/main.tex` L27387–27456 `sec:equal-mass-no-orbit-curve`):**
For any index parameter `θ ∈ (3/4, 1)` and binary limits `0 < b_* < r_*` with short-binary
relation `Tsq = -(1 + θ)² b_*³ / 2 < 0`, no `(r₄, b₄)` can satisfy both the constant-`I` /
constant-`U` conservation equations and the longer binary's order-4 Newton equation. -/
theorem equal_mass_curve_r4_contradiction
    {θ r_star b_star Tsq r₄ b₄ : ℝ}
    (hθ_lo : 3 / 4 < θ) (hθ_hi : θ < 1)
    (hb_pos : 0 < b_star) (hbr : b_star < r_star)
    (hTsq : Tsq = -(1 + θ) ^ 2 * b_star ^ 3 / 2)
    (h_cons_I : 2 * r_star * r₄ + 2 * b_star * b₄ =
      -16 * Tsq ^ 2 / ((2 - θ) ^ 2 * (2 + θ) ^ 2))
    (h_cons_U : r₄ / r_star ^ 2 + b₄ / b_star ^ 2 =
      4 * Tsq * (((2 - θ) ^ 2)⁻¹ + ((2 + θ) ^ 2)⁻¹))
    (h_newton_r4 :
      let A₂ := (2 - θ) ^ 2
      let B₂ := (2 + θ) ^ 2
      let ν := 1 - θ
      let E := -8 * Tsq * (A₂⁻¹ + 3 * B₂⁻¹) / r_star ^ 2
      r₄ = r_star * (Tsq * E * (4 - 2 * ν) / (4 * (16 - ν ^ 2))) / 2) :
    False := by
  have hr_pos : 0 < r_star := lt_trans hb_pos hbr
  set A₂ := (2 - θ) ^ 2
  set B₂ := (2 + θ) ^ 2
  have hA₂_pos : 0 < A₂ := sq_pos_of_pos (by linarith)
  have hB₂_pos : 0 < B₂ := sq_pos_of_pos (by linarith)
  have hTsq_neg : Tsq < 0 := by
    rw [hTsq]
    have hpos : 0 < (1 + θ) ^ 2 * b_star ^ 3 / 2 := by positivity
    linarith
  -- Step 1: Conservation laws force r₄ > 0
  have h_elim : (r_star / b_star ^ 3 - 1 / r_star ^ 2) * r₄ =
      4 * (-Tsq) / (A₂ * B₂) * (A₂ + B₂ - (1 + θ) ^ 2) := by
    have lhs_eq : (r_star / b_star ^ 3 - 1 / r_star ^ 2) * r₄ =
        (2 * r_star * r₄ + 2 * b_star * b₄) / (2 * b_star ^ 3) -
          (r₄ / r_star ^ 2 + b₄ / b_star ^ 2) := by
      field_simp [hb_pos.ne', hr_pos.ne']
      ring
    rw [lhs_eq, h_cons_I, h_cons_U]
    have hT_sub : Tsq ^ 2 / b_star ^ 3 = (-Tsq) * (1 + θ) ^ 2 / 2 := by
      rw [hTsq]; field_simp [hb_pos.ne']
    calc -16 * Tsq ^ 2 / (A₂ * B₂) / (2 * b_star ^ 3) - 4 * Tsq * (A₂⁻¹ + B₂⁻¹)
      _ = -8 * (Tsq ^ 2 / b_star ^ 3) / (A₂ * B₂) - 4 * Tsq * (A₂⁻¹ + B₂⁻¹) := by ring
      _ = -8 * ((-Tsq) * (1 + θ) ^ 2 / 2) / (A₂ * B₂) - 4 * Tsq * (A₂⁻¹ + B₂⁻¹) := by
          rw [hT_sub]
      _ = 4 * (-Tsq) / (A₂ * B₂) * (A₂ + B₂ - (1 + θ) ^ 2) := by
          field_simp [hA₂_pos.ne', hB₂_pos.ne']
          ring
  have hpoly_pos : 0 < A₂ + B₂ - (1 + θ) ^ 2 := by
    dsimp [A₂, B₂]
    nlinarith [sq_nonneg (θ - 1)]
  have hrhs_pos : 0 < 4 * (-Tsq) / (A₂ * B₂) * (A₂ + B₂ - (1 + θ) ^ 2) :=
    mul_pos (div_pos (by linarith) (mul_pos hA₂_pos hB₂_pos)) hpoly_pos
  have hcoeff_pos : 0 < r_star / b_star ^ 3 - 1 / r_star ^ 2 := by
    have hcube : b_star ^ 3 < r_star ^ 3 := by
      have hid : r_star ^ 3 - b_star ^ 3 =
          (r_star - b_star) * (r_star ^ 2 + r_star * b_star + b_star ^ 2) := by ring
      have hfac_pos : 0 < (r_star - b_star) * (r_star ^ 2 + r_star * b_star + b_star ^ 2) :=
        mul_pos (sub_pos.mpr hbr) (by positivity)
      linarith
    have hfac : r_star / b_star ^ 3 - 1 / r_star ^ 2 =
        (r_star ^ 3 - b_star ^ 3) / (b_star ^ 3 * r_star ^ 2) := by
      field_simp [hb_pos.ne', hr_pos.ne']
    rw [hfac]
    exact div_pos (sub_pos.mpr hcube) (by positivity)
  have hr₄_pos : 0 < r₄ := by
    rw [← h_elim] at hrhs_pos
    exact (mul_pos_iff_of_pos_left hcoeff_pos).mp hrhs_pos
  -- Step 2: Binary order-4 Newton matrix forces r₄ < 0
  dsimp only at h_newton_r4
  set ν := 1 - θ
  set E := -8 * Tsq * (A₂⁻¹ + 3 * B₂⁻¹) / r_star ^ 2
  have hE_pos : 0 < E := by
    dsimp [E]
    have hsum_inv : 0 < A₂⁻¹ + 3 * B₂⁻¹ := by positivity
    have hnum : 0 < -8 * Tsq * (A₂⁻¹ + 3 * B₂⁻¹) :=
      mul_pos (by linarith) hsum_inv
    exact div_pos hnum (sq_pos_of_pos hr_pos)
  have hν_lo : 0 < ν := by dsimp [ν]; linarith
  have hν_hi : ν < 1 / 4 := by dsimp [ν]; linarith
  have hnum_neg : Tsq * E * (4 - 2 * ν) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hTsq_neg hE_pos) (by linarith)
  have hden_pos : 0 < 4 * (16 - ν ^ 2) := by nlinarith
  have hr₄_neg : r₄ < 0 := by
    rw [h_newton_r4]
    have hq_neg : Tsq * E * (4 - 2 * ν) / (4 * (16 - ν ^ 2)) < 0 :=
      div_neg_of_neg_of_pos hnum_neg hden_pos
    have hm_neg : r_star * (Tsq * E * (4 - 2 * ν) / (4 * (16 - ν ^ 2))) < 0 :=
      mul_neg_of_pos_of_neg hr_pos hq_neg
    linarith
  linarith

/-- **Finite-Triangle Distinct-Cube Clearing Identity (`saari_equal_mass.tex` L4280–4283):**
For any `z₁ + z₂ + z₃ = 0` over a commutative ring `R`, with `kᵢ = zᵢ³`,
`q = z₁ z₂ + z₂ z₃ + z₃ z₁`, and `s = z₁ z₂ z₃`, clearing denominators in
`∑_{i=1}^3 1 / (zᵢ⁵ (kⱼ - k_ℓ))` yields `-q² (q⁶ + 8 q³ s² + 9 s⁴)` identically. -/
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

/-- **Finite-Triangle Degenerate-Heron Clearing Identity (`saari_equal_mass.tex` L4284–4287):**
For `z₁ + z₂ + z₃ = 0`, multiplying `2 ∑ᵢ βᵢ⁴ - (∑ᵢ βᵢ²)²` (`βᵢ = 1/zᵢ`) by `s⁴` yields
`q (q³ + 8 s²)` identically. -/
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

/-- **Finite-Triangle Cubic-Root (`q = 0`) Exclusion (`saari_equal_mass.tex` L4369–4399):**
For any physical invariant pair `0 ≤ J` with `54 ≤ K`, the cubic-root profile
equations `K ≤ (3/4) ‖∑ λᵢ‖²`, `‖∑ λᵢ³‖/‖∑ λᵢ‖ = 1 + (2/7)(1 - J/K)`, and `λᵢ² (a - xᵢ) = a`
(where `‖xᵢ‖ = ρ > 0` and `‖xᵢ - xⱼ‖ = √3 ρ` for `i ≠ j`) have no solution in `ℂ`. -/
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
    have hmul : 4 * ‖a - x i₀‖ < r ^ 2 * ‖a - x i₀‖ :=
      mul_lt_mul_of_pos_right h4 hpos_d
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
    have hsum3 : (∑ i : Fin 3, ‖lam i‖) = ‖lam 0‖ + ‖lam 1‖ + ‖lam 2‖ :=
      Fin.sum_univ_three _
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
      have hnn := norm_nonneg (lam j)
      nlinarith [sq_nonneg ‖lam j‖]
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
    have hr3 : 2 * (r + 2) < r ^ 3 - 2 := by
      nlinarith [sq_nonneg (r - 6)]
    linarith
  have hdiv_gt_2 : 2 < ‖∑ i, lam i ^ 3‖ / ‖∑ i, lam i‖ :=
    (lt_div_iff₀ hsum_pos).mpr hcube_gt_2
  linarith

end Saari
