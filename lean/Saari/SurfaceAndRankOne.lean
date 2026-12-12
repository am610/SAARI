import Saari.DimensionZero

/-!
# Equal-Mass Surface Boundary Obstructions & Persistent Rank-One Mechanics (`0 sorry`)

This file formalizes in Lean 4 (`0 sorry`, `0 axiom`) two major sections of `manuscript/main.tex`
that previously lay completely outside the Lean formalization:

1. **Equal-Mass `d = 2` Fixed Double-Pair Surface Boundary Obstructions
   (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`):**
   - **Antipodal Crossing-Square & Paired Reciprocal Nonvanishing
     (`antipodal_crossing_squares_and_reciprocals`, Section `sec:no-equal-mass-orbit-surface`):**
     At any generic point of a fixed double-pair infinity component (`p₁ = p₂, p₃ = p₄`), the four
     crossing squares `Z₀(βⱼ B₀ - αᵢ A₀)` (`α = β = (-1/2, 1/2)`) split into two antipodal pairs
     whose squares have ratio `-1`, so no signed-root choice can cancel either pair's reciprocal sum
     (`r₁⁻¹ + r₂⁻¹ ≠ 0`).
   - **External Relative Force-Potential Identity (`surface_crossing_force_potential_identity`,
     Section `sec:no-equal-mass-orbit-surface`):**
     Proves `A₀ E_u⁺ + B₀ E_v⁺ = -2 H₀` across all 16 signed-root branches and deduces
     `f / (2 R) + g / (2 R) = (λ² / 2) H₀` at equal Kepler radii `λ² = -2 / R³`.
   - **Half-Integer Harmonic Radial-Operator Contradiction
     (`equal_mass_surface_half_harmonic_contradiction`, Sections `sec:no-equal-mass-orbit-surface`, `sec:no-distinct-centers-infinity`):**
     Proves via genuine `HasDerivAt` calculus on `H₀(τ) = c₀ exp(-λ τ / 2)` that the common radial
     operator `∂_τ³ - λ² ∂_τ` produces `(3/8) λ³ H₀` on the potential side versus `(3/4) λ³ H₀`
     from `(∂_τ + 2λ)(f/(2R) + g/(2R))` on the force side, ruling out any nonzero `c₀`.

2. **Persistent Rank-One Four-Body Force Decomposition & Positive Determinant
   (`manuscript/main.tex` Section `sec:persistent-rank-one`):**
   - **Internal Newtonian Torque Vanishing (`sum_mass_wedgeC_newtonianAccelC`):**
     `∑ᵢ mᵢ (zᵢ ∧ Fᵢ(z)) = 0` for every `n`, `G`, `m`, and `z`.
   - **Common-Scalar Residual Force Collinearity (`rank_one_residual_forces_collinear`,
     Section `sec:persistent-rank-one`):**
     For any four positive masses `m : Fin 4 → ℝ` and centered collision-free `z : Fin 4 → ℂ`, if
     bodies `0` and `1` satisfy `F₀(z) = λ z₀` and `F₁(z) = λ z₁` (`λ : ℝ`), then total force and
     torque balance force a unique real scalar `p : ℝ` with
     `m₂(F₂(z) - λ z₂) = p(z₂ - z₃)` and `m₃(F₃(z) - λ z₃) = -p(z₂ - z₃)`.
   - **Euler–Virial & Relative Acceleration Equations (`rank_one_virial_and_rel_accel`,
     Section `sec:persistent-rank-one`):**
     Proves `-U(z) = λ I(z) + p ‖z₂ - z₃‖²` and `F₂(z) - F₃(z) = (λ + (m₂⁻¹ + m₃⁻¹) p)(z₂ - z₃)`.
   - **Strict Positivity of the `(λ, p)` System Determinant (`rank_one_determinant_pos`,
     Section `sec:persistent-rank-one`):**
     Proves `0 < (m₂⁻¹ + m₃⁻¹) I(z) - ‖z₂ - z₃‖²` for every centered collision-free four-body state.
-/

namespace Saari

open scoped BigOperators
open Finset Set

/-! ## 1. Equal-Mass `d = 2` Fixed Double-Pair Surface Boundary Obstructions -/

/-- Equal-mass signed pair-center offsets `α = (-1/2, 1/2)` (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`). -/
noncomputable def unitPairOffset : Fin 2 → ℂ
  | 0 => -(1 / 2 : ℂ)
  | 1 => (1 / 2 : ℂ)

/-- Leading rescaled crossing square `s_{ij} = Z₀ (βⱼ B₀ - αᵢ A₀)` (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`). -/
noncomputable def surfaceCrossingSq (A₀ B₀ Z₀ : ℂ) (i j : Fin 2) : ℂ :=
  Z₀ * (unitPairOffset j * B₀ - unitPairOffset i * A₀)

/-- **Antipodal Reciprocal Non-Cancellation (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`, `0 sorry`):**
If two nonzero complex roots `r₁, r₂` satisfy `r₂² = -r₁²`, their reciprocal sum `r₁⁻¹ + r₂⁻¹` is
strictly nonzero for every choice of branch signs. -/
theorem antipodal_reciprocal_sum_ne_zero {r₁ r₂ : ℂ} (hr₁ : r₁ ≠ 0) (hsq : r₂ ^ 2 = -(r₁ ^ 2)) :
    r₁⁻¹ + r₂⁻¹ ≠ 0 := by
  have hr₂ : r₂ ≠ 0 := by
    intro h0
    rw [h0, sq, zero_mul, eq_comm, neg_eq_zero] at hsq
    exact hr₁ (sq_eq_zero_iff.mp hsq)
  intro hsum
  have hmul : (r₁⁻¹ + r₂⁻¹) * (r₁ * r₂) = 0 := by rw [hsum, zero_mul]
  have hexp : (r₁⁻¹ + r₂⁻¹) * (r₁ * r₂) = r₂ + r₁ := by
    field_simp [hr₁, hr₂]
  rw [hexp] at hmul
  have hr₂_eq : r₂ = -r₁ := eq_neg_of_add_eq_zero_left hmul
  rw [hr₂_eq, neg_sq] at hsq
  have h2 : (2 : ℂ) * r₁ ^ 2 = 0 := by linear_combination hsq
  have hr1_sq : r₁ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact hr₁ (sq_eq_zero_iff.mp hr1_sq)

/-- **Antipodal Crossing-Square Structure (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`, `0 sorry`):**
The diagonal `(0,0),(1,1)` and off-diagonal `(0,1),(1,0)` crossing squares are exact negatives of
each other (`s₁₁ = -s₀₀` and `s₁₀ = -s₀₁`), so for any signed roots `a_{ij}² = s_{ij}` away from
`Z₀ = 0` and `A₀ = ±B₀`, both antipodal reciprocal pairs `(a₀₀⁻¹ + a₁₁⁻¹)` and `(a₀₁⁻¹ + a₁₀⁻¹)`
are strictly nonzero. -/
theorem antipodal_crossing_squares_and_reciprocals
    {A₀ B₀ Z₀ : ℂ} {a : Fin 2 → Fin 2 → ℂ}
    (hZ : Z₀ ≠ 0) (hdiff : A₀ ≠ B₀) (hsum : A₀ + B₀ ≠ 0)
    (ha_sq : ∀ i j, (a i j) ^ 2 = surfaceCrossingSq A₀ B₀ Z₀ i j) :
    surfaceCrossingSq A₀ B₀ Z₀ 1 1 = -surfaceCrossingSq A₀ B₀ Z₀ 0 0 ∧
    surfaceCrossingSq A₀ B₀ Z₀ 1 0 = -surfaceCrossingSq A₀ B₀ Z₀ 0 1 ∧
    (a 0 0)⁻¹ + (a 1 1)⁻¹ ≠ 0 ∧
    (a 0 1)⁻¹ + (a 1 0)⁻¹ ≠ 0 := by
  have hd_opp : surfaceCrossingSq A₀ B₀ Z₀ 1 1 = -surfaceCrossingSq A₀ B₀ Z₀ 0 0 := by
    unfold surfaceCrossingSq unitPairOffset; ring
  have ho_opp : surfaceCrossingSq A₀ B₀ Z₀ 1 0 = -surfaceCrossingSq A₀ B₀ Z₀ 0 1 := by
    unfold surfaceCrossingSq unitPairOffset; ring
  have hs00_ne : surfaceCrossingSq A₀ B₀ Z₀ 0 0 ≠ 0 := by
    have h00 : surfaceCrossingSq A₀ B₀ Z₀ 0 0 = (1 / 2 : ℂ) * Z₀ * (A₀ - B₀) := by
      unfold surfaceCrossingSq unitPairOffset; ring
    rw [h00]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hZ) (sub_ne_zero.mpr hdiff)
  have hs01_ne : surfaceCrossingSq A₀ B₀ Z₀ 0 1 ≠ 0 := by
    have h01 : surfaceCrossingSq A₀ B₀ Z₀ 0 1 = (1 / 2 : ℂ) * Z₀ * (A₀ + B₀) := by
      unfold surfaceCrossingSq unitPairOffset; ring
    rw [h01]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hZ) hsum
  have ha00_ne : a 0 0 ≠ 0 := by
    intro h0; apply hs00_ne; rw [← ha_sq 0 0, h0]; simp
  have ha01_ne : a 0 1 ≠ 0 := by
    intro h0; apply hs01_ne; rw [← ha_sq 0 1, h0]; simp
  have hsq_d : (a 1 1) ^ 2 = -(a 0 0) ^ 2 := by rw [ha_sq 1 1, ha_sq 0 0, hd_opp]
  have hsq_o : (a 1 0) ^ 2 = -(a 0 1) ^ 2 := by rw [ha_sq 1 0, ha_sq 0 1, ho_opp]
  exact ⟨hd_opp, ho_opp, antipodal_reciprocal_sum_ne_zero ha00_ne hsq_d,
    antipodal_reciprocal_sum_ne_zero ha01_ne hsq_o⟩

/-- **Equal-Mass Surface Crossing-Force & Potential Identity (`manuscript/main.tex` Section `sec:no-equal-mass-orbit-surface`,
`0 sorry`):**
For any nonzero signed roots `a_{ij}` satisfying `a_{ij}² = Z₀ (βⱼ B₀ - αᵢ A₀)`, the leading
external relative forces `E_u⁺ = ∑_{i,j} 2 αᵢ Z₀ / a_{ij}³` and
`E_v⁺ = ∑_{i,j} (-2 βⱼ) Z₀ / a_{ij}³` satisfy `A₀ E_u⁺ + B₀ E_v⁺ = -2 H₀` (`H₀ = ∑_{i,j} a_{ij}⁻¹`),
and at equal radii `R ≠ 0` with `λ² = -2 / R³`, `f / (2 R) + g / (2 R) = (λ² / 2) H₀`. -/
theorem surface_crossing_force_potential_identity
    {A₀ B₀ Z₀ R lam : ℂ} {a : Fin 2 → Fin 2 → ℂ}
    (ha_nz : ∀ i j, a i j ≠ 0)
    (ha_sq : ∀ i j, (a i j) ^ 2 = surfaceCrossingSq A₀ B₀ Z₀ i j)
    (hR : R ≠ 0) (hlam : lam ^ 2 = -2 / R ^ 3) :
    let H₀ := ∑ i : Fin 2, ∑ j : Fin 2, (a i j)⁻¹
    let E_u := ∑ i : Fin 2, ∑ j : Fin 2, 2 * unitPairOffset i * Z₀ / (a i j) ^ 3
    let E_v := ∑ i : Fin 2, ∑ j : Fin 2, (-2 * unitPairOffset j) * Z₀ / (a i j) ^ 3
    let f := A₀ * E_u / R ^ 2
    let g := B₀ * E_v / R ^ 2
    A₀ * E_u + B₀ * E_v = -2 * H₀ ∧
    f / (2 * R) + g / (2 * R) = (lam ^ 2 / 2) * H₀ := by
  intro H₀ E_u E_v f g
  have hcomb : A₀ * E_u + B₀ * E_v = -2 * H₀ := by
    dsimp [E_u, E_v, H₀]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hnum : A₀ * (2 * unitPairOffset i * Z₀ / (a i j) ^ 3) +
        B₀ * ((-2 * unitPairOffset j) * Z₀ / (a i j) ^ 3) =
        (-2 * surfaceCrossingSq A₀ B₀ Z₀ i j) / (a i j) ^ 3 := by
      unfold surfaceCrossingSq; ring
    rw [hnum, ← ha_sq i j]
    have hnz := ha_nz i j
    field_simp [hnz]
  refine ⟨hcomb, ?_⟩
  dsimp [f, g]
  have hfg : A₀ * E_u / R ^ 2 / (2 * R) + B₀ * E_v / R ^ 2 / (2 * R) =
      (A₀ * E_u + B₀ * E_v) / (2 * R ^ 3) := by
    field_simp [hR]
  rw [hfg, hcomb, hlam]
  field_simp [hR]

private lemma hasDerivAt_cexp_linear (μ c₀ : ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => c₀ * Complex.exp (μ * (s : ℂ)))
      (c₀ * μ * Complex.exp (μ * (τ : ℂ))) τ := by
  have hd_lin : HasDerivAt (fun s : ℝ => μ * (s : ℂ)) μ τ := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.const_mul μ
    simpa using h2
  have hd_exp := (Complex.hasDerivAt_exp (μ * (τ : ℂ))).scomp τ hd_lin
  have hd_mul := hd_exp.const_mul c₀
  refine hd_mul.congr_deriv ?_
  simp [smul_eq_mul, mul_assoc]

/-- **Equal-Mass `d = 2` Half-Harmonic Radial-Operator Contradiction
(`manuscript/main.tex` Sections `sec:no-equal-mass-orbit-surface`, `sec:no-distinct-centers-infinity`, `0 sorry`):**
For `H₀(τ) = c₀ exp(-λ τ / 2)` (`λ ≠ 0`), applying `∂_τ³ - λ² ∂_τ` yields `(3/8) λ³ H₀(τ)` while
applying `∂_τ + 2λ` to `(λ² / 2) H₀(τ)` yields `(3/4) λ³ H₀(τ)`; hence equality of the potential
and force radial operators at any `τ : ℝ` forces `c₀ = 0`, contradicting `c₀ ≠ 0`. -/
theorem equal_mass_surface_half_harmonic_contradiction
    {lam c₀ : ℂ} (hlam : lam ≠ 0) (hc₀ : c₀ ≠ 0) (τ : ℝ) :
    let μ : ℂ := -lam / 2
    let H₀ : ℝ → ℂ := fun s => c₀ * Complex.exp (μ * (s : ℂ))
    let d1 : ℝ → ℂ := fun s => c₀ * μ * Complex.exp (μ * (s : ℂ))
    let d2 : ℝ → ℂ := fun s => c₀ * μ ^ 2 * Complex.exp (μ * (s : ℂ))
    let d3 : ℝ → ℂ := fun s => c₀ * μ ^ 3 * Complex.exp (μ * (s : ℂ))
    let F_rhs : ℝ → ℂ := fun s => (lam ^ 2 / 2) * H₀ s
    let dF_rhs : ℝ → ℂ := fun s => (lam ^ 2 / 2) * d1 s
    HasDerivAt H₀ (d1 τ) τ ∧
    HasDerivAt d1 (d2 τ) τ ∧
    HasDerivAt d2 (d3 τ) τ ∧
    HasDerivAt F_rhs (dF_rhs τ) τ ∧
    d3 τ - lam ^ 2 * d1 τ = (3 / 8 : ℂ) * lam ^ 3 * H₀ τ ∧
    dF_rhs τ + 2 * lam * F_rhs τ = (3 / 4 : ℂ) * lam ^ 3 * H₀ τ ∧
    d3 τ - lam ^ 2 * d1 τ ≠ dF_rhs τ + 2 * lam * F_rhs τ := by
  intro μ H₀ d1 d2 d3 F_rhs dF_rhs
  have hd1 : HasDerivAt H₀ (d1 τ) τ := hasDerivAt_cexp_linear μ c₀ τ
  have hd2 : HasDerivAt d1 (d2 τ) τ := by
    have h := hasDerivAt_cexp_linear μ (c₀ * μ) τ
    refine h.congr_deriv ?_; dsimp [d2]; ring
  have hd3 : HasDerivAt d2 (d3 τ) τ := by
    have h := hasDerivAt_cexp_linear μ (c₀ * μ ^ 2) τ
    refine h.congr_deriv ?_; dsimp [d3]; ring
  have hdF : HasDerivAt F_rhs (dF_rhs τ) τ := hd1.const_mul (lam ^ 2 / 2)
  have hpot_op : d3 τ - lam ^ 2 * d1 τ = (3 / 8 : ℂ) * lam ^ 3 * H₀ τ := by
    dsimp [d3, d1, H₀, μ]; ring
  have hforce_op : dF_rhs τ + 2 * lam * F_rhs τ = (3 / 4 : ℂ) * lam ^ 3 * H₀ τ := by
    dsimp [dF_rhs, F_rhs, d1, H₀, μ]; ring
  refine ⟨hd1, hd2, hd3, hdF, hpot_op, hforce_op, ?_⟩
  rw [hpot_op, hforce_op]
  intro heq
  have hdiff : (-(3 / 8 : ℂ)) * lam ^ 3 * (c₀ * Complex.exp (μ * (τ : ℂ))) = 0 := by
    dsimp [H₀] at heq; linear_combination heq
  have hnz : (-(3 / 8 : ℂ)) * lam ^ 3 * (c₀ * Complex.exp (μ * (τ : ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hlam))
      (mul_ne_zero hc₀ (Complex.exp_ne_zero _))
  exact hnz hdiff

/-! ## 2. Persistent Rank-One Four-Body Force Equations & Positive Determinant -/

/-- **Static Internal Newtonian Torque Vanishing (`0 sorry`):**
Total internal gravitational torque `∑ᵢ mᵢ (zᵢ ∧ Fᵢ(z))` vanishes identically for all `n, G, m, z`. -/
theorem sum_mass_wedgeC_newtonianAccelC {n : ℕ} (G : ℝ) (m : Fin n → ℝ) (z : Fin n → ℂ) :
    (∑ i : Fin n, m i * wedgeC (z i) (newtonianAccelC G m z i)) = 0 := by
  have hexp : ∀ i : Fin n, m i * wedgeC (z i) (newtonianAccelC G m z i) =
      ∑ j ∈ univ.erase i, G * m i * m j / ‖z j - z i‖ ^ 3 * wedgeC (z i) (z j - z i) := by
    intro i
    unfold newtonianAccelC
    have h1 : (G : ℂ) * ∑ j ∈ univ.erase i, ((m j / ‖z j - z i‖ ^ 3 : ℝ) : ℂ) * (z j - z i) =
        ∑ j ∈ univ.erase i, (((G * m j / ‖z j - z i‖ ^ 3 : ℝ)) : ℂ) * (z j - z i) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by push_cast; ring
    rw [h1, wedgeC_sum_real_mul, mul_sum]
    refine sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  -- Symmetrize via sum_erase_symmetrize
  rw [sum_erase_symmetrize]
  suffices hzero : (∑ i : Fin n, ∑ j ∈ univ.erase i,
      (G * m i * m j / ‖z j - z i‖ ^ 3 * wedgeC (z i) (z j - z i) +
       G * m j * m i / ‖z i - z j‖ ^ 3 * wedgeC (z j) (z i - z j))) = 0 by
    rw [hzero, mul_zero]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have hnorm : ‖z i - z j‖ = ‖z j - z i‖ := norm_sub_rev _ _
  rw [hnorm]
  calc G * m i * m j / ‖z j - z i‖ ^ 3 * wedgeC (z i) (z j - z i) +
       G * m j * m i / ‖z j - z i‖ ^ 3 * wedgeC (z j) (z i - z j)
    _ = G * m i * m j / ‖z j - z i‖ ^ 3 *
        (wedgeC (z i) (z j - z i) + wedgeC (z j) (z i - z j)) := by ring
    _ = 0 := by rw [wedgeC_add_swap, mul_zero]

private lemma complex_eq_real_mul_of_wedgeC_zero {ℓ R : ℂ} (hℓ : ℓ ≠ 0) (hw : wedgeC ℓ R = 0) :
    R = ((dotC ℓ R / ‖ℓ‖ ^ 2 : ℝ) : ℂ) * ℓ := by
  have hnorm_pos : 0 < ‖ℓ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hℓ)
  have hnorm_eq : ‖ℓ‖ ^ 2 = ℓ.re ^ 2 + ℓ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  unfold wedgeC at hw
  unfold dotC
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hnorm_eq] at hnorm_pos ⊢
    field_simp [hnorm_pos.ne']
    linear_combination -ℓ.im * hw
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hnorm_eq] at hnorm_pos ⊢
    field_simp [hnorm_pos.ne']
    linear_combination ℓ.re * hw

/-- **Rank-One Residual Force Collinearity (`manuscript/main.tex` Section `sec:persistent-rank-one`, `0 sorry`):**
For four positive masses `m : Fin 4 → ℝ` and centered collision-free `z : Fin 4 → ℂ`, if
`F₀(z) = λ z₀` and `F₁(z) = λ z₁` (`λ : ℝ`), then there exists a unique real scalar `p : ℝ` such
that `m₂ (F₂(z) - λ z₂) = p (z₂ - z₃)` and `m₃ (F₃(z) - λ z₃) = -p (z₂ - z₃)`. -/
theorem rank_one_residual_forces_collinear
    {G : ℝ} {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {z : Fin 4 → ℂ} (hc : centerOfMassC m z = 0) (hcoll : Function.Injective z)
    {lam : ℝ}
    (hF0 : newtonianAccelC G m z 0 = (lam : ℂ) * z 0)
    (hF1 : newtonianAccelC G m z 1 = (lam : ℂ) * z 1) :
    ∃! p : ℝ,
      (m 2 : ℂ) * (newtonianAccelC G m z 2 - (lam : ℂ) * z 2) = (p : ℂ) * (z 2 - z 3) ∧
      (m 3 : ℂ) * (newtonianAccelC G m z 3 - (lam : ℂ) * z 3) = -(p : ℂ) * (z 2 - z 3) := by
  have hM_ne : totalMass m ≠ 0 := (totalMass_pos hm).ne'
  have hsum_z : (∑ i : Fin 4, (m i : ℂ) * z i) = 0 :=
    sum_mass_mul_eq_zero_of_centerOfMassC_zero hM_ne hc
  have hsum_F : (∑ i : Fin 4, (m i : ℂ) * newtonianAccelC G m z i) = 0 :=
    sum_mass_mul_newtonianAccelC G m z
  let R : ℂ := (m 2 : ℂ) * (newtonianAccelC G m z 2 - (lam : ℂ) * z 2)
  let R₃ : ℂ := (m 3 : ℂ) * (newtonianAccelC G m z 3 - (lam : ℂ) * z 3)
  have hR_sum : R + R₃ = 0 := by
    have htot : (∑ i : Fin 4, (m i : ℂ) * (newtonianAccelC G m z i - (lam : ℂ) * z i)) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib]
      have hlam_sum : (∑ i : Fin 4, (m i : ℂ) * ((lam : ℂ) * z i)) =
          (lam : ℂ) * ∑ i : Fin 4, (m i : ℂ) * z i := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      rw [hsum_F, hlam_sum, hsum_z, mul_zero, sub_zero]
    rw [Fin.sum_univ_four] at htot
    rw [hF0, hF1, sub_self, sub_self, mul_zero, mul_zero, zero_add, zero_add] at htot
    exact htot
  have hR₃_eq : R₃ = -R := eq_neg_of_add_eq_zero_right hR_sum
  let ℓ : ℂ := z 2 - z 3
  have hℓ_ne : ℓ ≠ 0 := sub_ne_zero.mpr fun heq => absurd (hcoll heq) (by decide)
  have hwedge_zero : wedgeC ℓ R = 0 := by
    have htorq := sum_mass_wedgeC_newtonianAccelC G m z
    rw [Fin.sum_univ_four] at htorq
    have hw_lin : ∀ i : Fin 4,
        m i * wedgeC (z i) (newtonianAccelC G m z i) =
        wedgeC (z i) ((m i : ℂ) * (newtonianAccelC G m z i - (lam : ℂ) * z i)) := by
      intro i
      unfold wedgeC
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hw_lin 0, hw_lin 1, hw_lin 2, hw_lin 3] at htorq
    rw [hF0, hF1, sub_self, sub_self, mul_zero, mul_zero] at htorq
    have hw0 : ∀ u : ℂ, wedgeC u 0 = 0 := fun u => by unfold wedgeC; simp
    rw [hw0, hw0, zero_add, zero_add] at htorq
    change wedgeC (z 2) R + wedgeC (z 3) R₃ = 0 at htorq
    rw [hR₃_eq] at htorq
    have hdiff_w : wedgeC (z 2 - z 3) R = wedgeC (z 2) R + wedgeC (z 3) (-R) := by
      unfold wedgeC; simp; ring
    dsimp [ℓ]; rw [hdiff_w]; exact htorq
  let p₀ : ℝ := dotC ℓ R / ‖ℓ‖ ^ 2
  have hR_eq : R = (p₀ : ℂ) * ℓ := complex_eq_real_mul_of_wedgeC_zero hℓ_ne hwedge_zero
  refine ⟨p₀, ⟨hR_eq, ?_⟩, ?_⟩
  · change R₃ = -(p₀ : ℂ) * ℓ
    rw [hR₃_eq, hR_eq, neg_mul]
  · rintro p ⟨hp1, _⟩
    change R = (p : ℂ) * ℓ at hp1
    have heq_c : (p : ℂ) * ℓ = (p₀ : ℂ) * ℓ := hp1.symm.trans hR_eq
    exact Complex.ofReal_injective (mul_right_cancel₀ hℓ_ne heq_c)

/-- **Rank-One Euler–Virial & Relative Acceleration Equations (`manuscript/main.tex` Section `sec:persistent-rank-one`,
`0 sorry`):**
When `F₀ = λ z₀`, `F₁ = λ z₁`, `m₂ (F₂ - λ z₂) = p ℓ`, and `m₃ (F₃ - λ z₃) = -p ℓ` (`ℓ = z₂ - z₃`),
Euler homogeneity and Newton's equations yield `-U(z) = λ I(z) + p ‖z₂ - z₃‖²` and
`F₂(z) - F₃(z) = (λ + (m₂⁻¹ + m₃⁻¹) p)(z₂ - z₃)`. -/
theorem rank_one_virial_and_rel_accel
    {G : ℝ} {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {z : Fin 4 → ℂ} (hc : centerOfMassC m z = 0) (hcoll : Function.Injective z)
    {lam p : ℝ}
    (hF0 : newtonianAccelC G m z 0 = (lam : ℂ) * z 0)
    (hF1 : newtonianAccelC G m z 1 = (lam : ℂ) * z 1)
    (hF2 : (m 2 : ℂ) * (newtonianAccelC G m z 2 - (lam : ℂ) * z 2) = (p : ℂ) * (z 2 - z 3))
    (hF3 : (m 3 : ℂ) * (newtonianAccelC G m z 3 - (lam : ℂ) * z 3) = -(p : ℂ) * (z 2 - z 3)) :
    -potentialEnergyC G m z = lam * momentOfInertiaC m z + p * ‖z 2 - z 3‖ ^ 2 ∧
    newtonianAccelC G m z 2 - newtonianAccelC G m z 3 =
      (((lam + ((m 2)⁻¹ + (m 3)⁻¹) * p : ℝ)) : ℂ) * (z 2 - z 3) := by
  have hm2_ne : m 2 ≠ 0 := (hm 2).ne'
  have hm3_ne : m 3 ≠ 0 := (hm 3).ne'
  have hm2c_ne : (m 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2_ne
  have hm3c_ne : (m 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm3_ne
  have hF2_val : newtonianAccelC G m z 2 =
      (lam : ℂ) * z 2 + (((p / m 2 : ℝ)) : ℂ) * (z 2 - z 3) := by
    apply mul_left_cancel₀ hm2c_ne
    push_cast
    field_simp [hm2c_ne]
    linear_combination hF2
  have hF3_val : newtonianAccelC G m z 3 =
      (lam : ℂ) * z 3 - (((p / m 3 : ℝ)) : ℂ) * (z 2 - z 3) := by
    apply mul_left_cancel₀ hm3c_ne
    push_cast
    field_simp [hm3c_ne]
    linear_combination hF3
  refine ⟨?_, ?_⟩
  · have heu := (euler_virial_pairing G m z hcoll).symm
    rw [heu, Fin.sum_univ_four, hF0, hF1, hF2_val, hF3_val]
    have hI : momentOfInertiaC m z =
        m 0 * ‖z 0‖ ^ 2 + m 1 * ‖z 1‖ ^ 2 + m 2 * ‖z 2‖ ^ 2 + m 3 * ‖z 3‖ ^ 2 := by
      unfold momentOfInertiaC
      dsimp only
      rw [hc]
      simp only [sub_zero, Fin.sum_univ_four]
    rw [hI, ← dotC_self_eq_norm_sq (z 0), ← dotC_self_eq_norm_sq (z 1),
        ← dotC_self_eq_norm_sq (z 2), ← dotC_self_eq_norm_sq (z 3),
        ← dotC_self_eq_norm_sq (z 2 - z 3)]
    unfold dotC
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hm2_ne, hm3_ne]
    ring
  · rw [hF2_val, hF3_val]
    push_cast
    field_simp [hm2c_ne, hm3c_ne]
    ring

/-- **Strict Positivity of the Rank-One `(λ, p)` Determinant (`manuscript/main.tex` Section `sec:persistent-rank-one`,
`0 sorry`):**
For any four positive masses `m : Fin 4 → ℝ` and any centered collision-free configuration
`z : Fin 4 → ℂ`, `(m₂⁻¹ + m₃⁻¹) I(z) - ‖z₂ - z₃‖² > 0`. -/
theorem rank_one_determinant_pos
    {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {z : Fin 4 → ℂ} (hc : centerOfMassC m z = 0) (hcoll : Function.Injective z) :
    0 < ((m 2)⁻¹ + (m 3)⁻¹) * momentOfInertiaC m z - ‖z 2 - z 3‖ ^ 2 := by
  have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
  have hbeta_pos : 0 < (m 2)⁻¹ + (m 3)⁻¹ := add_pos (inv_pos.mpr hm2) (inv_pos.mpr hm3)
  have hI : momentOfInertiaC m z =
      (m 0 * ‖z 0‖ ^ 2 + m 1 * ‖z 1‖ ^ 2) + (m 2 * ‖z 2‖ ^ 2 + m 3 * ‖z 3‖ ^ 2) := by
    unfold momentOfInertiaC
    dsimp only
    rw [hc]
    simp only [sub_zero, Fin.sum_univ_four]
    ring
  -- Bodies 0 and 1 cannot both sit at the origin by collision-freeness (`z 0 ≠ z 1`)
  have h01_pos : 0 < m 0 * ‖z 0‖ ^ 2 + m 1 * ‖z 1‖ ^ 2 := by
    by_cases hz0 : z 0 = 0
    · have hz1_ne : z 1 ≠ 0 := fun hz1 =>
        absurd (hcoll (hz1.trans hz0.symm)) (by decide)
      have hn1 : 0 < ‖z 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz1_ne)
      have hp1 : 0 < m 1 * ‖z 1‖ ^ 2 := mul_pos hm1 hn1
      have hnn0 : 0 ≤ m 0 * ‖z 0‖ ^ 2 := by positivity
      linarith
    · have hn0 : 0 < ‖z 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hp0 : 0 < m 0 * ‖z 0‖ ^ 2 := mul_pos hm0 hn0
      have hnn1 : 0 ≤ m 1 * ‖z 1‖ ^ 2 := by positivity
      linarith
  -- Two-body Lagrange identity for bodies 2 and 3:
  -- ((m₂⁻¹ + m₃⁻¹)(m₂ ‖z₂‖² + m₃ ‖z₃‖²) - ‖z₂ - z₃‖²) = ‖m₂ z₂ + m₃ z₃‖² / (m₂ m₃) ≥ 0
  have h23_lag : ((m 2)⁻¹ + (m 3)⁻¹) * (m 2 * ‖z 2‖ ^ 2 + m 3 * ‖z 3‖ ^ 2) - ‖z 2 - z 3‖ ^ 2 =
      ‖(m 2 : ℂ) * z 2 + (m 3 : ℂ) * z 3‖ ^ 2 / (m 2 * m 3) := by
    rw [← dotC_self_eq_norm_sq (z 2), ← dotC_self_eq_norm_sq (z 3),
        ← dotC_self_eq_norm_sq (z 2 - z 3),
        ← dotC_self_eq_norm_sq ((m 2 : ℂ) * z 2 + (m 3 : ℂ) * z 3)]
    unfold dotC
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hm2.ne', hm3.ne']
    ring
  have h23_nn : 0 ≤ ((m 2)⁻¹ + (m 3)⁻¹) * (m 2 * ‖z 2‖ ^ 2 + m 3 * ‖z 3‖ ^ 2) -
      ‖z 2 - z 3‖ ^ 2 := by
    rw [h23_lag]
    positivity
  have h01_term : 0 < ((m 2)⁻¹ + (m 3)⁻¹) * (m 0 * ‖z 0‖ ^ 2 + m 1 * ‖z 1‖ ^ 2) :=
    mul_pos hbeta_pos h01_pos
  rw [hI]
  linarith

end Saari

