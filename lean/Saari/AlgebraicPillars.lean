import Saari.DimensionZero

/-!
# Core Algebraic, Symplectic, Square, and Positive-Dimension Obstruction Pillars (`0 sorry`)

This file proves in Lean 4 (`0 sorry`) the key algebraic, geometric, symplectic, and local
obstruction theorems underlying the positive-dimension exclusions (`d = 3`, `d = 2`, `d = 1`)
and the exact square check across `manuscript/main.tex` and `saari_equal_mass.tex`:

1. **Planar Four-Body Gram Odd-Cubic Identity & Square Obstruction (`d = 2` / `d = 1` in
   `saari_equal_mass.tex`):**
   - Exact Klein-four invariance and odd-cubic decomposition
     `planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ = planarGramEven(...) + (1/8) e₁ e₂ e₃`.
   - Exact vanishing `planarGramDet_of_complex_eq_zero` for all planar configurations `z : Fin 4 → ℂ`.
   - Algebraic square obstruction: on any partial-potential fiber `rⱼ + bⱼ = sⱼ`, `rⱼ bⱼ = sⱼ / Cⱼ`,
     planarity forces `∏ⱼ sⱼ(sⱼ - 4/Cⱼ) = (8 * P / (s₁ s₂ s₃))²` to be an explicit rational square.
2. **Exact Square Central Configuration, 4th-Derivative `HasDerivAt` Bridge, Trajectory Rigidity,
   and Stretching False Lead (`manuscript/main.tex` Section `sec:square` `sec:square`, `verification/square_pilot.py`):**
   - Unit-mass square `±1, ±i` satisfies `Fᵢ = -λ qᵢ` with `λ = (1 + 2√2)/4`.
   - Genuine `HasDerivAt` connection `2 U' = squareI3` and `2 U'' = squareI4`, exact sum-of-squares
     decomposition `I⁽⁴⁾ + λ I'' = 6 a² + 3√2 (b + c)² + (2 + 8√2)(p² + q²)` at `d = -a`, full
     trajectory rigidity (`constant_inertia_through_square_is_relative_equilibrium`) for any square
     of any size/orientation/mass, and the hyperbolic stretching false lead (`I⁽⁴⁾ = 6 λ > 0`).
3. **Symplectic 2D Isotropicity & 7-Point Circular-Plane Double-Cover Equal-Mass Forcing
   (`d = 2`, `manuscript/main.tex` Sections `sec:affine-dependence`, `sec:surface-forces-equal-masses` `sec:surface-forces-equal-masses`):**
   - Any alternating bilinear form on a 2D vector space with a nonzero kernel vector vanishes
     identically (proving isotropicity of any two-dimensional orbit surface tangent to `v_H`).
   - Exact `m`-weighted inner product formula on mass-centered subset indicators `e_S`,
     non-orthogonality of singletons to all 7 multi-edge boundary points, exact double-pair
     orthogonality equations `m₁ m₄ = m₂ m₃`, `m₁ m₃ = m₂ m₄`, `m₁ m₂ = m₃ m₄`, the `xor`-coloring
     disconnection proof, and the full 14-vertex 7-point reduction (`seven_point_divisor_forces_equal_masses`).
4. **Equal-Mass Curve (`d = 1`) 4th-Order Sign Contradiction & Finite-Triangle Leading Profiles
   (`manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve` `sec:equal-mass-no-orbit-curve`,
   `saari_equal_mass.tex`):**
   - Automatic `b_* < r_*` deduction from coincident-center indices and exact sign contradiction
     `r₄ > 0` vs `r₄ < 0` for all `θ ∈ (3/4, 1)`.
   - Exact clearing identities `-q²(q⁶ + 8 q³ s² + 9 s⁴)` and `q(q³ + 8 s²)` for centered triples
     `z₁ + z₂ + z₃ = 0`, and complex-equation exclusion `finite_triangle_cubic_root_exclusion_complex`
     deriving `a ≠ 0` and norm bounds directly from the complex cubic-root profile equations.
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
`planarGramDet` strictly invariant (`saari_equal_mass.tex`). -/
theorem planarGramDet_klein_four {K : Type*} [Field K] [CharZero K]
    (σ₁ σ₂ σ₃ e₁ e₂ e₃ : K) :
    planarGramDet σ₁ σ₂ σ₃ e₁ (-e₂) (-e₃) = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ ∧
    planarGramDet σ₁ σ₂ σ₃ (-e₁) e₂ (-e₃) = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ ∧
    planarGramDet σ₁ σ₂ σ₃ (-e₁) (-e₂) e₃ = planarGramDet σ₁ σ₂ σ₃ e₁ e₂ e₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold planarGramDet; ring)

/-- Exact odd-cubic decomposition (`saari_equal_mass.tex`):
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

/-- **Planar Gram Square Obstruction (`saari_equal_mass.tex`):**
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
(`manuscript/main.tex` Section "The derivative test"). -/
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

/-- **Square Central Configuration Theorem (`manuscript/main.tex` Section "The derivative test"):**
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
`(a, b, c, d, p, q)` (`manuscript/main.tex` Section `sec:square`, `verification/square_pilot.py`). -/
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

/-- **Exact Sum-of-Squares Decomposition at the Square (`manuscript/main.tex` Section `sec:square`):**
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

/-- **4th-Order Velocity Rigidity at the Square (`manuscript/main.tex` Section `sec:square`):**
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

/-- **Stretching Square Counterexample (`manuscript/main.tex` Section `sec:square`):**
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

/-- Every centered planar velocity `w : Fin 4 → ℂ` (`centerOfMassC 1 w = 0`) has the exact form
`squareVel a b c d p q` (`manuscript/main.tex` Section `sec:square`). -/
theorem squareVel_surjective {w : Fin 4 → ℂ}
    (hw : centerOfMassC (fun _ => (1 : ℝ)) w = 0) :
    ∃ a b c d p q : ℝ, w = squareVel a b c d p q := by
  have hM : totalMass (fun _ : Fin 4 => (1 : ℝ)) ≠ 0 := by unfold totalMass; norm_num
  have hsum := sum_mass_mul_eq_zero_of_centerOfMassC_zero hM hw
  simp only [Complex.ofReal_one, one_mul, Fin.sum_univ_four] at hsum
  have hre : (w 0).re + (w 1).re + (w 2).re + (w 3).re = 0 := by
    have := congrArg Complex.re hsum; simpa using this
  have him : (w 0).im + (w 1).im + (w 2).im + (w 3).im = 0 := by
    have := congrArg Complex.im hsum; simpa using this
  refine ⟨((w 0).re - (w 1).re) / 2, ((w 2).re - (w 3).re) / 2,
          ((w 0).im - (w 1).im) / 2, ((w 2).im - (w 3).im) / 2,
          ((w 0).re + (w 1).re) / 2, ((w 0).im + (w 1).im) / 2, ?_⟩
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    (unfold squareVel; apply Complex.ext <;> simp <;> linarith)

private lemma inv_sqrt2_fifth : (1 : ℝ) / (Real.sqrt 2) ^ 5 = Real.sqrt 2 / 8 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
      _ = 4 * Real.sqrt 2 := by rw [hsq]; ring
  rw [hp5]; field_simp [hs2]; linarith [hsq]

/-- **Genuine Calculus Bridge (`I''' = 2 U'`, `I⁽⁴⁾ = 2 U''` at the Square):**
`squareI3` and `squareI4` coincide identically with `2 * potentialDeriv1C` and
`2 * potentialDeriv2C` (`manuscript/main.tex` Sections "The derivative test", `sec:square`). -/
theorem squareI3_I4_eq_mechanical (a b c d p q : ℝ) :
    2 * potentialDeriv1C 1 (fun _ => (1 : ℝ)) squareConfig (squareVel a b c d p q) =
      squareI3 a b c d p q ∧
    2 * potentialDeriv2C 1 (fun _ => (1 : ℝ)) squareConfig (squareVel a b c d p q) =
      squareI4 a b c d p q := by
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
  have he0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have he1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have he2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have he3 : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  have hd3 : ∀ x : ℝ, x / (Real.sqrt 2) ^ 3 = x * (Real.sqrt 2 / 4) := fun x => by
    rw [div_eq_mul_one_div, inv_sqrt2_cube]
  have hd5 : ∀ x : ℝ, x / (Real.sqrt 2) ^ 5 = x * (Real.sqrt 2 / 8) := fun x => by
    rw [div_eq_mul_one_div, inv_sqrt2_fifth]
  constructor
  · unfold potentialDeriv1C squareI3
    rw [Fin.sum_univ_four, he0, he1, he2, he3]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn01, hn10, hn23, hn32, hn02, hn20, hn03, hn30, hn12, hn21, hn13, hn31,
      hd3, one_mul]
    unfold squareConfig squareVel dotC
    simp
    ring
  · unfold potentialDeriv2C squareI4
    simp_rw [square_central_configuration]
    rw [Fin.sum_univ_four, he0, he1, he2, he3]
    simp only [mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, sum_insert,
      sum_singleton, hn01, hn10, hn23, hn32, hn02, hn20, hn03, hn30, hn12, hn21, hn13, hn31,
      hd3, hd5, one_mul]
    unfold squareConfig squareVel squareLambda dotC
    simp
    linear_combination 2 * hs2_sq

/-- **End-to-End Trajectory Rigidity Through Any Square (`manuscript/main.tex` Section `sec:square`):**
Any collision-free planar Newtonian solution with four identical positive masses (`G > 0`, `m₀ > 0`)
and constant moment of inertia on `(a, b)` that passes through a square configuration (of any
size/orientation `u ≠ 0` and any center-of-mass position) at some instant `t₀ ∈ Ioo a b` is a
uniform `SO(2)` relative equilibrium across `(a, b)`. -/
theorem constant_inertia_through_square_is_relative_equilibriumC
    {G m₀ a b : ℝ} {z w : ℝ → Fin 4 → ℂ} {t₀ : ℝ} {u : ℂ}
    (hSol : IsNewtonianSolutionC G (fun _ => m₀) a b z w)
    (hConst : HasConstantMomentOfInertiaC (fun _ => m₀) a b z)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hu : u ≠ 0)
    (hsq_pos : ∀ i : Fin 4, z t₀ i - centerOfMassC (fun _ => m₀) (z t₀) = u * squareConfig i) :
    IsRelativeEquilibriumC (fun _ => m₀) a b z := by
  -- Step 1: Pass to G = 1 and centered frame
  obtain ⟨hSol1, hcm_G, _, hConst1, hRE_G⟩ := unit_gravity_reduction hSol
  obtain ⟨hSol0, hcent0, hcentw0, hI0_eq, hRE_cm⟩ := center_of_mass_reduction hSol1
  let m' : ℝ := G * m₀
  let z₀ : ℝ → Fin 4 → ℂ := fun t i => z t i - centerOfMassC (fun _ => m') (z t)
  let w₀ : ℝ → Fin 4 → ℂ := fun t i => w t i - centerOfMassC (fun _ => m') (w t)
  have hm'_pos : 0 < m' := mul_pos hSol.hG (hSol.hm 0)
  have hz₀_t₀ : ∀ i : Fin 4, z₀ t₀ i = u * squareConfig i := by
    intro i; dsimp [z₀]; rw [hcm_G (z t₀)]; exact hsq_pos i
  -- Step 2: Rescale space by u⁻¹ and time by α = √(m' / ‖u‖³) so Z(0) = squareConfig, G = 1, m = 1
  let r : ℝ := ‖u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  let α : ℝ := Real.sqrt (m' / r ^ 3)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hm'_pos hr3_pos)
  have hα_sq : α ^ 2 = m' / r ^ 3 := Real.sq_sqrt (div_pos hm'_pos hr3_pos).le
  have hαc_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  let a' : ℝ := (a - t₀) * α
  let b' : ℝ := (b - t₀) * α
  have hab' : a' < b' := mul_lt_mul_of_pos_right (by linarith [ht₀.1, ht₀.2]) hα_pos
  have h0_mem : (0 : ℝ) ∈ Set.Ioo a' b' := by
    dsimp [a', b']
    exact ⟨mul_neg_of_neg_of_pos (by linarith [ht₀.1]) hα_pos,
           mul_pos (by linarith [ht₀.2]) hα_pos⟩
  let timeOf : ℝ → ℝ := fun τ => t₀ + τ / α
  have htime_mem : ∀ τ ∈ Set.Ioo a' b', timeOf τ ∈ Set.Ioo a b := by
    intro τ hτ
    dsimp [timeOf, a', b'] at hτ ⊢
    have h1 : a - t₀ < τ / α := (lt_div_iff₀ hα_pos).mpr hτ.1
    have h2 : τ / α < b - t₀ := (div_lt_iff₀ hα_pos).mpr hτ.2
    constructor <;> linarith
  have htime_deriv : ∀ τ : ℝ, HasDerivAt timeOf (α⁻¹) τ := fun τ => by
    have hd : HasDerivAt (fun s => t₀ + s * α⁻¹) (0 + 1 * α⁻¹) τ :=
      (hasDerivAt_const τ t₀).add ((hasDerivAt_id τ).mul_const α⁻¹)
    simpa [timeOf, div_eq_mul_inv] using hd
  let Z : ℝ → Fin 4 → ℂ := fun τ i => u⁻¹ * z₀ (timeOf τ) i
  let W : ℝ → Fin 4 → ℂ := fun τ i => (α : ℂ)⁻¹ * u⁻¹ * w₀ (timeOf τ) i
  have hSolZ : IsNewtonianSolutionC 1 (fun _ => (1 : ℝ)) a' b' Z W := by
    refine ⟨hab', zero_lt_one, fun _ => zero_lt_one, ?_, ?_, ?_⟩
    · intro τ hτ i j hij
      exact hSol0.collisionFree (timeOf τ) (htime_mem τ hτ) (mul_left_cancel₀ (inv_ne_zero hu) hij)
    · intro τ hτ i
      have hd := ((hSol0.hasDeriv_pos (timeOf τ) (htime_mem τ hτ) i).scomp τ (htime_deriv τ)).const_mul u⁻¹
      have hfn : (fun x => u⁻¹ * ((fun s => z₀ s i) ∘ timeOf) x) = fun s => Z s i := rfl
      have hdv : u⁻¹ * (α⁻¹ • w₀ (timeOf τ) i) = W τ i := by
        dsimp [W]
        rw [Complex.ofReal_inv]
        ring
      rw [hfn, hdv] at hd
      exact hd
    · intro τ hτ i
      have hd := ((hSol0.hasDeriv_vel (timeOf τ) (htime_mem τ hτ) i).scomp τ (htime_deriv τ)).const_mul
        ((α : ℂ)⁻¹ * u⁻¹)
      have hfn : (fun x => (α : ℂ)⁻¹ * u⁻¹ * ((fun s => w₀ s i) ∘ timeOf) x) = fun s => W s i := rfl
      have hsmul : (α : ℂ)⁻¹ * u⁻¹ * (α⁻¹ • newtonianAccelC 1 (fun _ => m') (z₀ (timeOf τ)) i) =
          (α : ℂ)⁻¹ * u⁻¹ *
            (newtonianAccelC 1 (fun _ => m') (z₀ (timeOf τ)) i * ((α⁻¹ : ℝ) : ℂ)) := by
        rw [Complex.real_smul]
        ring
      have hacc : (α : ℂ)⁻¹ * u⁻¹ *
          (newtonianAccelC 1 (fun _ => m') (z₀ (timeOf τ)) i * ((α⁻¹ : ℝ) : ℂ)) =
          newtonianAccelC 1 (fun _ => (1 : ℝ)) (Z τ) i := by
        unfold newtonianAccelC Z
        simp only [Complex.ofReal_one, one_mul, sum_mul, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hdiff : u⁻¹ * z₀ (timeOf τ) j - u⁻¹ * z₀ (timeOf τ) i =
            u⁻¹ * (z₀ (timeOf τ) j - z₀ (timeOf τ) i) := by ring
        have hnorm : ‖u⁻¹ * (z₀ (timeOf τ) j - z₀ (timeOf τ) i)‖ =
            r⁻¹ * ‖z₀ (timeOf τ) j - z₀ (timeOf τ) i‖ := by
          rw [norm_mul, norm_inv]
        rw [hdiff, hnorm]
        set d := ‖z₀ (timeOf τ) j - z₀ (timeOf τ) i‖
        have hd_ne : d ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq =>
          (ne_of_mem_erase hj) (hSol0.collisionFree (timeOf τ) (htime_mem τ hτ) heq))
        have hscale_re : (m' / d ^ 3 : ℝ) * α⁻¹ * α⁻¹ = (1 : ℝ) / (r⁻¹ * d) ^ 3 := by
          have hα2_inv : α⁻¹ * α⁻¹ = r ^ 3 / m' := by
            have h1 : (α ^ 2)⁻¹ = (m' / r ^ 3)⁻¹ := congrArg Inv.inv hα_sq
            rw [inv_div] at h1
            calc α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by ring
              _ = r ^ 3 / m' := h1
          calc (m' / d ^ 3 : ℝ) * α⁻¹ * α⁻¹
            _ = (m' / d ^ 3) * (r ^ 3 / m') := by rw [mul_assoc, hα2_inv]
            _ = (1 : ℝ) / (r⁻¹ * d) ^ 3 := by field_simp [hm'_pos.ne', hr_pos.ne', hd_ne]
        have hscale_c : ((m' / d ^ 3 : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * (α : ℂ)⁻¹ =
            ((1 / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_inv]
          calc ((m' / d ^ 3 : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ)
            _ = (((m' / d ^ 3 : ℝ) * α⁻¹ * α⁻¹ : ℝ) : ℂ) := by push_cast; ring
            _ = ((1 / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) := by rw [hscale_re]
        calc (α : ℂ)⁻¹ * u⁻¹ * (((m' / d ^ 3 : ℝ) : ℂ) * (z₀ (timeOf τ) j - z₀ (timeOf τ) i) *
              ((α⁻¹ : ℝ) : ℂ))
          _ = (((m' / d ^ 3 : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * (α : ℂ)⁻¹) *
              (u⁻¹ * (z₀ (timeOf τ) j - z₀ (timeOf τ) i)) := by ring
          _ = ((1 / (r⁻¹ * d) ^ 3 : ℝ) : ℂ) * (u⁻¹ * (z₀ (timeOf τ) j - z₀ (timeOf τ) i)) := by
              rw [hscale_c]
      rw [hfn, hsmul, hacc] at hd
      exact hd
  have hm'_tot_ne : totalMass (fun _ : Fin 4 => m') ≠ 0 :=
    (totalMass_pos (fun _ : Fin 4 => hm'_pos)).ne'
  have hcentZ : ∀ τ, centerOfMassC (fun _ => (1 : ℝ)) (Z τ) = 0 := by
    intro τ
    have h0 := sum_mass_mul_eq_zero_of_centerOfMassC_zero hm'_tot_ne (hcent0 (timeOf τ))
    have hm'_c_ne : (m' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm'_pos.ne'
    have hsum_z0 : (∑ i : Fin 4, z₀ (timeOf τ) i) = 0 := by
      have hfactor : (∑ i : Fin 4, (m' : ℂ) * z₀ (timeOf τ) i) =
          (m' : ℂ) * ∑ i : Fin 4, z₀ (timeOf τ) i := (mul_sum _ _ _).symm
      rw [hfactor] at h0
      exact (mul_eq_zero.mp h0).resolve_left hm'_c_ne
    unfold centerOfMassC Z
    simp only [Complex.ofReal_one, one_mul, ← mul_sum, hsum_z0, mul_zero]
  have hcentW0 : centerOfMassC (fun _ => (1 : ℝ)) (W 0) = 0 := by
    have h0 := sum_mass_mul_eq_zero_of_centerOfMassC_zero hm'_tot_ne (hcentw0 (timeOf 0))
    have hm'_c_ne : (m' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm'_pos.ne'
    have hsum_w0 : (∑ i : Fin 4, w₀ (timeOf 0) i) = 0 := by
      have hfactor : (∑ i : Fin 4, (m' : ℂ) * w₀ (timeOf 0) i) =
          (m' : ℂ) * ∑ i : Fin 4, w₀ (timeOf 0) i := (mul_sum _ _ _).symm
      rw [hfactor] at h0
      exact (mul_eq_zero.mp h0).resolve_left hm'_c_ne
    unfold centerOfMassC W
    simp only [Complex.ofReal_one, one_mul, ← mul_sum, hsum_w0, mul_zero]
  rcases hConst1 hConst with ⟨I₁, hI₁⟩
  have hIZ_const : ∀ τ ∈ Set.Ioo a' b',
      momentOfInertiaC (fun _ => (1 : ℝ)) (Z τ) = I₁ / (m' * r ^ 2) := by
    intro τ hτ
    have hIt : momentOfInertiaC (fun _ => m') (z₀ (timeOf τ)) = I₁ := by
      rw [hI0_eq (timeOf τ), hI₁ (timeOf τ) (htime_mem τ hτ)]
    have hc0 : centerOfMassC (fun _ => m') (z₀ (timeOf τ)) = 0 := hcent0 (timeOf τ)
    dsimp only [momentOfInertiaC] at hIt ⊢
    rw [hc0] at hIt
    rw [hcentZ τ]
    simp only [sub_zero, one_mul] at hIt ⊢
    have hterm : ∀ i : Fin 4, ‖Z τ i‖ ^ 2 = r⁻¹ ^ 2 * ‖z₀ (timeOf τ) i‖ ^ 2 := fun i => by
      dsimp [Z]; rw [norm_mul, norm_inv, mul_pow]
    simp_rw [hterm, ← mul_sum]
    have hsum_m : (∑ i : Fin 4, m' * ‖z₀ (timeOf τ) i‖ ^ 2) =
        m' * ∑ i : Fin 4, ‖z₀ (timeOf τ) i‖ ^ 2 := (mul_sum _ _ _).symm
    rw [hsum_m] at hIt
    rw [← hIt]
    field_simp [hm'_pos.ne', hr_pos.ne']
  have hZ0 : Z 0 = squareConfig := by
    ext i; dsimp [Z, timeOf]; simp [hz₀_t₀ i, inv_mul_cancel_left₀ hu]
  -- Step 3: Vanishing of 1st, 2nd, 3rd, and 4th inertia derivatives at τ = 0 forces J = K
  rcases lagrange_jacobi hSolZ hcentZ with ⟨hIZ', hIZ''⟩
  have h_rad0 : ∀ τ ∈ Set.Ioo a' b', 2 * ∑ i, (1 : ℝ) * dotC (Z τ i) (W τ i) = 0 := by
    intro τ hτ
    have hconst : HasDerivAt (fun _ : ℝ => I₁ / (m' * r ^ 2)) 0 τ := hasDerivAt_const τ _
    have heq : (fun s => momentOfInertiaC (fun _ => (1 : ℝ)) (Z s)) =ᶠ[nhds τ]
        fun _ => I₁ / (m' * r ^ 2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a' b', isOpen_Ioo.mem_nhds hτ, hIZ_const⟩
    exact (hIZ' τ hτ).unique (hconst.congr_of_eventuallyEq heq)
  have h_vir0 : 4 * kineticEnergyC (fun _ => (1 : ℝ)) (W 0) -
      2 * potentialEnergyC 1 (fun _ => (1 : ℝ)) (Z 0) = 0 := by
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have heq : (fun s => 2 * ∑ i, (1 : ℝ) * dotC (Z s i) (W s i)) =ᶠ[nhds (0 : ℝ)] fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a' b', isOpen_Ioo.mem_nhds h0_mem, h_rad0⟩
    exact (hIZ'' 0 h0_mem).unique (hconst.congr_of_eventuallyEq heq)
  rcases constant_inertia_potential_derivs_zero (by decide) hSolZ hcentZ hIZ_const with
    ⟨_, hddU_zero⟩
  rcases squareVel_surjective hcentW0 with ⟨va, vb, vc, vd, vp, vq, hW0_eq⟩
  rcases squareI1_I2_eq_mechanical va vb vc vd vp vq with ⟨hm1, hm2⟩
  rcases squareI3_I4_eq_mechanical va vb vc vd vp vq with ⟨_, hm4⟩
  have hsI1 : squareI1 va vb vc vd vp vq = 0 := by
    rw [← hm1, ← hZ0, ← hW0_eq]
    simpa using h_rad0 0 h0_mem
  have hsI2 : squareI2 va vb vc vd vp vq = 0 := by
    rw [← hm2, ← hZ0, ← hW0_eq]; exact h_vir0
  have hsI4 : squareI4 va vb vc vd vp vq = 0 := by
    rw [← hm4, ← hZ0, ← hW0_eq, hddU_zero 0 h0_mem, mul_zero]
  rcases (square_jet_rigidity va vb vc vd vp vq).mp ⟨hsI1, hsI2, hsI4⟩ with
    ⟨rfl, rfl, rfl, rfl, rfl, hb2⟩
  -- Step 4: Conclude J = K along Z and invoke relativeEquilibrium_of_J_eq_K
  have hI_sq : momentOfInertiaC (fun _ => (1 : ℝ)) squareConfig = 4 := by
    dsimp only [momentOfInertiaC]
    have hc0 : centerOfMassC (fun _ => (1 : ℝ)) squareConfig = 0 := by
      unfold centerOfMassC totalMass squareConfig
      simp_rw [Fin.sum_univ_four]
      simp
    rw [hc0]
    unfold squareConfig
    rw [Fin.sum_univ_four]
    simp; norm_num
  have hI_val : I₁ / (m' * r ^ 2) = 4 := by
    have h0 := hIZ_const 0 h0_mem; rw [hZ0, hI_sq] at h0; exact h0.symm
  have hL0 : angularMomentumC (fun _ => (1 : ℝ)) (Z 0) (W 0) = -4 * vb := by
    rw [hZ0, hW0_eq]
    unfold angularMomentumC squareConfig squareVel wedgeC
    rw [Fin.sum_univ_four]; simp; ring
  have hU0 : potentialEnergyC 1 (fun _ => (1 : ℝ)) (Z 0) = 4 * squareLambda := by
    have heu := euler_virial_pairing 1 (fun _ => (1 : ℝ)) squareConfig squareConfig_injective
    have hlhs : (∑ i : Fin 4, (1 : ℝ) *
        dotC (squareConfig i) (newtonianAccelC 1 (fun _ => (1 : ℝ)) squareConfig i)) =
        -4 * squareLambda := by
      simp_rw [square_central_configuration]
      unfold squareConfig dotC
      rw [Fin.sum_univ_four]; simp; ring
    rw [hZ0]; linarith
  rcases constant_inertia_virial_and_bounds (by decide) hSolZ hcentZ hIZ_const with
    ⟨_, UZ₀, _, hUZ_const, _, _⟩
  have hUZ_eq : UZ₀ = 4 * squareLambda := by rw [← hUZ_const 0 h0_mem, hU0]
  have hREZ : IsRelativeEquilibriumC (fun _ => (1 : ℝ)) a' b' Z := by
    refine relativeEquilibrium_of_J_eq_K (by decide) hSolZ hcentZ hIZ_const (fun τ hτ => ?_)
    have hL_eq := angularMomentumC_const hSolZ τ hτ 0 h0_mem
    rw [hUZ_const τ hτ, hL_eq, hL0, hI_val, hUZ_eq]
    have hb2' : (-4 * vb) ^ 2 = 16 * squareLambda := by
      calc (-4 * vb) ^ 2 = 16 * vb ^ 2 := by ring
        _ = 16 * squareLambda := by rw [hb2]
    rw [hb2']
    ring
  -- Step 5: Transport relative equilibrium from Z back to z₀ and z
  rcases hREZ with ⟨τ₁, hτ₁, ωZ, hrotZ⟩
  have hrotZ0 : ∀ τ ∈ Set.Ioo a' b', ∀ i,
      Z τ i = Complex.exp (((ωZ * τ : ℝ) : ℂ) * Complex.I) * Z 0 i := by
    intro τ hτ i
    have h1 := hrotZ τ hτ i
    have h2 := hrotZ 0 h0_mem i
    rw [hcentZ τ, hcentZ τ₁, sub_zero, sub_zero] at h1
    rw [hcentZ 0, hcentZ τ₁, sub_zero, sub_zero] at h2
    have hexp : (((ωZ * (τ - τ₁) : ℝ) : ℂ) * Complex.I) =
        (((ωZ * τ : ℝ) : ℂ) * Complex.I + ((ωZ * (0 - τ₁) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    calc Z τ i
      _ = Complex.exp (((ωZ * (τ - τ₁) : ℝ) : ℂ) * Complex.I) * Z τ₁ i := h1
      _ = Complex.exp (((ωZ * τ : ℝ) : ℂ) * Complex.I +
            ((ωZ * (0 - τ₁) : ℝ) : ℂ) * Complex.I) * Z τ₁ i := by rw [hexp]
      _ = Complex.exp (((ωZ * τ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((ωZ * (0 - τ₁) : ℝ) : ℂ) * Complex.I) * Z τ₁ i) := by
          rw [Complex.exp_add, mul_assoc]
      _ = Complex.exp (((ωZ * τ : ℝ) : ℂ) * Complex.I) * Z 0 i := by rw [← h2]
  have hRE0 : IsRelativeEquilibriumC (fun _ => m') a b z₀ := by
    refine ⟨t₀, ht₀, ωZ * α, fun t ht i => ?_⟩
    rw [hcent0 t, hcent0 t₀, sub_zero, sub_zero]
    let τ : ℝ := (t - t₀) * α
    have hτ_mem : τ ∈ Set.Ioo a' b' := by
      dsimp [τ, a', b']
      exact ⟨mul_lt_mul_of_pos_right (by linarith [ht.1]) hα_pos,
             mul_lt_mul_of_pos_right (by linarith [ht.2]) hα_pos⟩
    have htime_inv : timeOf τ = t := by
      dsimp [timeOf, τ]; field_simp [hα_pos.ne']; ring
    have hz_rel : z₀ t i = u * Z τ i := by
      dsimp [Z]; rw [htime_inv, mul_inv_cancel_left₀ hu]
    have hz0_rel : z₀ t₀ i = u * Z 0 i := by
      dsimp [Z, timeOf]; simp [mul_inv_cancel_left₀ hu]
    rw [hz_rel, hz0_rel, hrotZ0 τ hτ_mem i]
    have hexp_eq : ωZ * τ = ωZ * α * (t - t₀) := by dsimp [τ]; ring
    rw [hexp_eq]
    ring
  exact hRE_G.mp (hRE_cm.mp hRE0)

/-- **Euclidean `ℝ²` End-to-End Trajectory Rigidity Through Any Square (`manuscript/main.tex` Section `sec:square`):**
Any collision-free planar Newtonian solution in `Plane = ℝ²` with four identical positive masses
(`G > 0`, `m₀ > 0`) and constant moment of inertia on `(a, b)` that passes through a square
configuration of any positive radius `r > 0`, orientation `θ`, and center-of-mass position at some
`t₀ ∈ Ioo a b` is a uniform `SO(2)` relative equilibrium across `(a, b)`. -/
theorem constant_inertia_through_square_is_relative_equilibrium
    {G m₀ a b : ℝ} {q v : ℝ → Fin 4 → Plane} {t₀ r θ : ℝ}
    (hSol : IsNewtonianSolution G (fun _ => m₀) a b q v)
    (hConst : HasConstantMomentOfInertia (fun _ => m₀) a b q)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hr : 0 < r)
    (hsq_pos : ∀ i : Fin 4, q t₀ i - centerOfMass (fun _ => m₀) (q t₀) =
      r • rot2D θ (planeEquivComplex.symm (squareConfig i))) :
    IsRelativeEquilibrium (fun _ => m₀) a b q := by
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  let z : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (v t i)
  have hSolC : IsNewtonianSolutionC G (fun _ => m₀) a b z w := by
    refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
    · intro t ht i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_pos t ht i)
    · intro t ht i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_vel t ht i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G (fun _ => m₀) (q t) i) =
          newtonianAccelC G (fun _ => m₀) (z t) i :=
        planeEquivComplex_newtonianAccel G (fun _ => m₀) (q t) i
      rw [← hacc]
      exact hd
  have hConstC : HasConstantMomentOfInertiaC (fun _ => m₀) a b z := by
    rcases hConst with ⟨I₀, hI₀⟩
    exact ⟨I₀, fun t ht => by simpa [z, planeEquivComplex_momentOfInertia] using hI₀ t ht⟩
  let u : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hsqC : ∀ i : Fin 4, z t₀ i - centerOfMassC (fun _ => m₀) (z t₀) = u * squareConfig i := by
    intro i
    have hstep := congrArg planeEquivComplex (hsq_pos i)
    rw [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_smul_eq_mul,
        planeEquivComplex_rot2D, planeEquivComplex.apply_symm_apply] at hstep
    simpa [z, u, mul_assoc] using hstep
  rcases constant_inertia_through_square_is_relative_equilibriumC hSolC hConstC ht₀ hu hsqC with
    ⟨t₁, ht₁, ω, hREC⟩
  refine ⟨t₁, ht₁, ω, fun t ht i => ?_⟩
  apply planeEquivComplex.injective
  simpa [map_sub, planeEquivComplex_centerOfMass, planeEquivComplex_rot2D, z] using hREC t ht i

/-! ## 3. Symplectic 2D Isotropicity & Bipartite Double-Cover Equal-Mass Theorem -/

/-- **2D Skew-Symmetric Radical Vanishing (`manuscript/main.tex` Section `sec:affine-dependence`):**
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
(`manuscript/main.tex` Section `sec:surface-forces-equal-masses`). -/
noncomputable def massCenteredInd (m : Fin 4 → ℝ) (S : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  (if i ∈ S then 1 else 0) - (∑ j ∈ S, m j) / totalMass m

/-- Mass-weighted bilinear pairing `⟨u, v⟩_m = ∑ᵢ mᵢ uᵢ vᵢ` on `Fin 4 → ℝ`. -/
def massInner (m : Fin 4 → ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i, m i * u i * v i

/-- Exact pairing formula (`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):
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

/-- **Singleton Non-Orthogonality (`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):**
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

/-- Exact double-pair `m`-orthogonality equations (`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):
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

/-- Adjacency on a conjugation double cover `Bool × α`: an edge joins opposite
planes (`x.1 ≠ y.1`) at `adj`-incident base points (`adj x.2 y.2`). -/
def doubleCoverAdj {α : Type*} (adj : α → α → Prop) (x y : Bool × α) : Prop :=
  x.1 ≠ y.1 ∧ adj x.2 y.2

/-- **Bipartite Double-Cover Disconnection Lemma (`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):**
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

/-- **Surface Pairing Divisor Forces Equal Masses (`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):**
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

/-- All 7 multi-edge projective coincidence types in a circular plane (`manuscript/main.tex`
Section `sec:surface-forces-equal-masses`): `Sum.inl i` (`i : Fin 4`) represents the 4 triple coincidences (singleton `{i}`),
and `Sum.inr p` (`p : Fin 3`) represents the 3 disjoint-pair coincidences (`doublePairSet p`). -/
abbrev CircularMultiEdge := Fin 4 ⊕ Fin 3

/-- Canonical nonempty proper label subset representing each of the 7 circular multi-edge points. -/
def circularMultiEdgeSet : CircularMultiEdge → Finset (Fin 4)
  | Sum.inl i => {i}
  | Sum.inr p => doublePairSet p

lemma circularMultiEdgeSet_nonempty_proper (c : CircularMultiEdge) :
    (circularMultiEdgeSet c).Nonempty ∧ circularMultiEdgeSet c ≠ univ := by
  cases c with
  | inl i =>
    refine ⟨singleton_nonempty i, fun h => ?_⟩
    have hcard := congrArg Finset.card h
    simp [circularMultiEdgeSet] at hcard
  | inr p =>
    fin_cases p <;> decide

/-- **Full 7-Point (14-Vertex Double Cover) Circular Pairing Divisor Theorem
(`manuscript/main.tex` Section `sec:surface-forces-equal-masses`):**
On the 14-vertex conjugation double cover `Bool × CircularMultiEdge` of all 7 multi-edge points
(4 singletons + 3 double-pairs), any nonempty conjugation-invariant subset `D` connected via
`m`-orthogonal opposite-plane incidences contains no singletons (by `singleton_ind_not_orthogonal`)
and forces `m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3`. -/
theorem seven_point_divisor_forces_equal_masses {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set (Bool × CircularMultiEdge)}
    (hne : D.Nonempty)
    (hconj : ∀ x ∈ D, (!x.1, x.2) ∈ D)
    (hconn : ∀ x ∈ D, ∀ y ∈ D, Relation.ReflTransGen
      (doubleCoverAdj (fun c₁ c₂ => c₁ ≠ c₂ ∧
        massInner m (massCenteredInd m (circularMultiEdgeSet c₁))
          (massCenteredInd m (circularMultiEdgeSet c₂)) = 0)) x y) :
    (∀ b i, (b, Sum.inl i) ∉ D) ∧ (m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 3) := by
  let rel := doubleCoverAdj (fun c₁ c₂ => c₁ ≠ c₂ ∧
    massInner m (massCenteredInd m (circularMultiEdgeSet c₁))
      (massCenteredInd m (circularMultiEdgeSet c₂)) = 0)
  have hno_step_from_singleton : ∀ (b : Bool) (i : Fin 4) (y : Bool × CircularMultiEdge),
      ¬ rel (b, Sum.inl i) y := by
    rintro b i ⟨by', cy⟩ ⟨_, _, horth⟩
    rcases circularMultiEdgeSet_nonempty_proper cy with ⟨hcy_ne, hcy_pr⟩
    exact singleton_ind_not_orthogonal hm i hcy_ne hcy_pr horth
  have hsingleton_stuck_aux : ∀ (x y : Bool × CircularMultiEdge),
      Relation.ReflTransGen rel x y → ∀ (b : Bool) (i : Fin 4),
        x = (b, Sum.inl i) → y = (b, Sum.inl i) := by
    intro x y hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => intro b i hx; exact hx
    | @head a c hac _ _ =>
      intro b i ha
      subst ha
      exact False.elim (hno_step_from_singleton b i c hac)
  have hno_sing : ∀ b i, (b, Sum.inl i) ∉ D := by
    intro b i hmem
    have hpath := hconn (b, Sum.inl i) hmem (!b, Sum.inl i) (hconj _ hmem)
    have heq := hsingleton_stuck_aux (b, Sum.inl i) (!b, Sum.inl i) hpath b i rfl
    cases b <;> simp at heq
  -- Project D onto D' ⊆ Bool × Fin 3
  let D' : Set (Bool × Fin 3) := { x | (x.1, Sum.inr x.2) ∈ D }
  have hD'_ne : D'.Nonempty := by
    rcases hne with ⟨⟨b, c⟩, hmem⟩
    cases c with
    | inl i => exact False.elim (hno_sing b i hmem)
    | inr p => exact ⟨(b, p), hmem⟩
  have hD'_conj : ∀ x ∈ D', (!x.1, x.2) ∈ D' := fun x hx => hconj (x.1, Sum.inr x.2) hx
  have hpath_proj : ∀ (u v : Bool × CircularMultiEdge),
      Relation.ReflTransGen rel u v →
      ∀ (bu bv : Bool) (pu pv : Fin 3),
        u = (bu, Sum.inr pu) → v = (bv, Sum.inr pv) →
        Relation.ReflTransGen
          (doubleCoverAdj (fun a b => a ≠ b ∧
            massInner m (massCenteredInd m (doublePairSet a))
              (massCenteredInd m (doublePairSet b)) = 0)) (bu, pu) (bv, pv) := by
    intro u v hp
    induction hp with
    | refl =>
      intro bu bv pu pv hu hv
      have h1 : (bu, Sum.inr pu) = (bv, Sum.inr pv) := hu.symm.trans hv
      injection h1 with hb hsum
      injection hsum with hp_eq
      subst hb; subst hp_eq
      exact Relation.ReflTransGen.refl
    | @tail w z _ hwz ih =>
      intro bu bv pu pv hu hz
      rcases w with ⟨bw, cw⟩
      cases cw with
      | inl i =>
        rcases hwz with ⟨_, _, horth⟩
        have horth_sym : massInner m (massCenteredInd m {i})
            (massCenteredInd m (circularMultiEdgeSet z.2)) = 0 := horth
        rcases circularMultiEdgeSet_nonempty_proper z.2 with ⟨hz_ne, hz_pr⟩
        exact False.elim (singleton_ind_not_orthogonal hm i hz_ne hz_pr horth_sym)
      | inr pw =>
        have ih_step := ih bu bw pu pw hu rfl
        subst hz
        rcases hwz with ⟨hbool, hne_c, horth⟩
        have hne_p : pw ≠ pv := fun heq => hne_c (by rw [heq])
        exact Relation.ReflTransGen.tail ih_step ⟨hbool, hne_p, horth⟩
  have hD'_conn : ∀ x ∈ D', ∀ y ∈ D',
      Relation.ReflTransGen
        (doubleCoverAdj (fun a b => a ≠ b ∧
          massInner m (massCenteredInd m (doublePairSet a))
            (massCenteredInd m (doublePairSet b)) = 0)) x y :=
    fun x hx y hy => hpath_proj (x.1, Sum.inr x.2) (y.1, Sum.inr y.2)
      (hconn _ hx _ hy) x.1 y.1 x.2 y.2 rfl rfl
  exact ⟨hno_sing, surface_divisor_forces_equal_masses hm hD'_ne hD'_conj hD'_conn⟩

/-! ## 4. Equal-Mass Curve (`d = 1`) Sign Contradiction & Finite-Triangle Profiles -/

/-- **Equal-Mass `d = 1` Coincident-Center 4th-Order Sign Contradiction
(`manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve` `sec:equal-mass-no-orbit-curve`):**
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

/-- Symmetric binary-index deduction (`manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`):
At a coincident-center pole with indices `1 - θ` and `1 + θ` (`θ ∈ (3/4, 1)`), the two binary
Kepler relations `Tsq = -(1 - θ)² r_*³ / 2 = -(1 + θ)² b_*³ / 2` automatically force `b_* < r_*`. -/
lemma b_star_lt_r_star_of_coincident_indices {θ r_star b_star Tsq : ℝ}
    (hθ_lo : 3 / 4 < θ) (hθ_hi : θ < 1)
    (hb_pos : 0 < b_star) (hr_pos : 0 < r_star)
    (hTsq_b : Tsq = -(1 + θ) ^ 2 * b_star ^ 3 / 2)
    (hTsq_r : Tsq = -(1 - θ) ^ 2 * r_star ^ 3 / 2) :
    b_star < r_star := by
  have heq : (1 - θ) ^ 2 * r_star ^ 3 = (1 + θ) ^ 2 * b_star ^ 3 := by
    linarith [hTsq_b, hTsq_r]
  have hcoeff_lt : (1 - θ) ^ 2 < (1 + θ) ^ 2 := by nlinarith
  have hb3_pos : 0 < b_star ^ 3 := pow_pos hb_pos 3
  have h_lt_cube : (1 - θ) ^ 2 * b_star ^ 3 < (1 - θ) ^ 2 * r_star ^ 3 := by
    calc (1 - θ) ^ 2 * b_star ^ 3 < (1 + θ) ^ 2 * b_star ^ 3 :=
          mul_lt_mul_of_pos_right hcoeff_lt hb3_pos
      _ = (1 - θ) ^ 2 * r_star ^ 3 := heq.symm
  have h1m_pos : 0 < (1 - θ) ^ 2 := sq_pos_of_pos (by linarith)
  have hcube : b_star ^ 3 < r_star ^ 3 := lt_of_mul_lt_mul_left h_lt_cube h1m_pos.le
  by_contra hge
  have hle : r_star ≤ b_star := not_lt.mp hge
  have hle3 : r_star ^ 3 ≤ b_star ^ 3 := by
    have hid : b_star ^ 3 - r_star ^ 3 =
        (b_star - r_star) * (b_star ^ 2 + b_star * r_star + r_star ^ 2) := by ring
    have hnn : 0 ≤ (b_star - r_star) * (b_star ^ 2 + b_star * r_star + r_star ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    linarith
  linarith

/-- Coincident-center `r₄` contradiction deriving `b_* < r_*` directly from both binary-index
equations (`manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`). -/
theorem equal_mass_curve_r4_contradiction_from_indices
    {θ r_star b_star Tsq r₄ b₄ : ℝ}
    (hθ_lo : 3 / 4 < θ) (hθ_hi : θ < 1)
    (hb_pos : 0 < b_star) (hr_pos : 0 < r_star)
    (hTsq_b : Tsq = -(1 + θ) ^ 2 * b_star ^ 3 / 2)
    (hTsq_r : Tsq = -(1 - θ) ^ 2 * r_star ^ 3 / 2)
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
    False :=
  equal_mass_curve_r4_contradiction hθ_lo hθ_hi hb_pos
    (b_star_lt_r_star_of_coincident_indices hθ_lo hθ_hi hb_pos hr_pos hTsq_b hTsq_r)
    hTsq_b h_cons_I h_cons_U h_newton_r4

/-- **Finite-Triangle Distinct-Cube Clearing Identity (`saari_equal_mass.tex`):**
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

/-- **Finite-Triangle Degenerate-Heron Clearing Identity (`saari_equal_mass.tex`):**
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

/-- **Finite-Triangle Cubic-Root (`q = 0`) Exclusion (`saari_equal_mass.tex`):**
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

/-- **Complex-Equation Finite-Triangle Cubic-Root (`q = 0`) Exclusion
(`saari_equal_mass.tex`):**
Directly takes the paper's exact complex Puiseux identities `K = (3/4) (∑ λᵢ)²`,
`(∑ λᵢ³) / (∑ λᵢ) = 1 + (2/7)(1 - J/K)` in `ℂ`, physical nonrigid range `0 ≤ J < K` with
`54 ≤ K`, and the pre-rescaling `a = 0 → J / K = 9 / 2` obstruction, deriving `a ≠ 0` and all
norm bounds inside Lean without pre-taking norms. -/
theorem finite_triangle_cubic_root_exclusion_complex
    {J K ρ : ℝ} {a : ℂ} {x lam : Fin 3 → ℂ}
    (hJ_nn : 0 ≤ J) (hJK_lt : J < K) (hK54 : 54 ≤ K)
    (hρ_pos : 0 < ρ)
    (ha_zero_obs : a = 0 → J / K = 9 / 2)
    (hx_norm : ∀ i, ‖x i‖ = ρ)
    (hx_sep : ∀ i j, i ≠ j → ‖x i - x j‖ = Real.sqrt 3 * ρ)
    (hlam_sq : ∀ i, lam i ^ 2 * (a - x i) = a)
    (hK_complex : (K : ℂ) = (3 / 4 : ℂ) * (∑ i, lam i) ^ 2)
    (hratio_complex :
      (∑ i, lam i ^ 3) / (∑ i, lam i) = ((1 + (2 / 7 : ℝ) * (1 - J / K) : ℝ) : ℂ)) :
    False := by
  have hK_pos : 0 < K := by linarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h92 := ha_zero_obs ha0
    have hlt1 : J / K < 1 := (div_lt_one hK_pos).mpr hJK_lt
    linarith
  have hK_sum : K ≤ (3 / 4 : ℝ) * ‖∑ i, lam i‖ ^ 2 := by
    have hnorm := congrArg norm hK_complex
    have hnorm_K : ‖(K : ℂ)‖ = K := by
      rw [Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
    have hnorm_34 : ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) := by norm_num
    rw [hnorm_K, norm_mul, hnorm_34, norm_pow] at hnorm
    linarith
  have hratio_norm : ‖∑ i, lam i ^ 3‖ / ‖∑ i, lam i‖ = 1 + (2 / 7 : ℝ) * (1 - J / K) := by
    have hnorm := congrArg norm hratio_complex
    have hrhs_pos : 0 ≤ 1 + (2 / 7 : ℝ) * (1 - J / K) := by
      have hle1 : J / K ≤ 1 := (div_le_one hK_pos).mpr hJK_lt.le
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrhs_pos] at hnorm
    exact hnorm
  exact finite_triangle_cubic_root_exclusion hJ_nn hK54 hρ_pos ha_ne hx_norm hx_sep
    hlam_sq hK_sum hratio_norm

end Saari
