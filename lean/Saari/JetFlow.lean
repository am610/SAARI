import Saari.DimensionZero
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# 17-Variable Rotating-Frame Polynomial Flow & Binyamini Jet Reduction (`0 sorry`)

This file formalizes Section `sec:finite-inertia-order` (`manuscript/main.tex` Section `sec:finite-inertia-order`)
establishing the polynomial-ODE structure underlying the explicit upper bound
`N_* ≤ 2^18 * 81^17` for the Uniform Derivative-Test Corollary:

1. **Explicit 17-Variable Polynomial Vector Field (`jetFlow17MvPoly`):**
   Working in the rotating orthonormal frame `(u(t), i u(t))` whose first axis
   `u(t) = (z₀(t) - z₃(t)) / ‖z₀(t) - z₃(t)‖` points from body 4 (`3 : Fin 4`) to body 1
   (`0 : Fin 4`), the 17 state variables (`Fin 17`) are:
   - `0`: `ℓ = ‖z₀ - z₃‖ > 0` (so `x₀ = (ℓ, 0)` and `x₃ = (0, 0)`),
   - `1, 2`: `x₁ = ((x₁)₁, (x₁)₂)` (components of `z₁ - z₃`),
   - `3, 4`: `x₂ = ((x₂)₁, (x₂)₂)` (components of `z₂ - z₃`),
   - `5, 6`: `y₀ = ((y₀)₁, (y₀)₂)` (components of `w₀ - w₃`, with angular rate `ω = r₀₃ (y₀)₂`),
   - `7, 8`: `y₁ = ((y₁)₁, (y₁)₂)` (components of `w₁ - w₃`),
   - `9, 10`: `y₂ = ((y₂)₁, (y₂)₂)` (components of `w₂ - w₃`),
   - `11..16`: the 6 reciprocal mutual distances `r₀₁, r₀₂, r₀₃, r₁₂, r₁₃, r₂₃`.
2. **Certified Degree Bounds (`0 sorry`):**
   - `jetFlow17MvPoly_totalDegree_le_five`: every component of `jetFlow17MvPoly m` has total
     degree `≤ 5` (`δ = 5`),
   - `jetInertia17MvPoly_totalDegree_le_two`: the quadratic Lagrange inertia observable
     `P = ∑_{i < j} mᵢ mⱼ |xⱼ - xᵢ|² - M I₀` has total degree `≤ 2` (`≤ d = 17`),
   - `binyamini_four_body_bound_eq`: Binyamini's multiplicity formula
     `2^(n + 1) * (d + (n - 1) * (δ - 1))^n` at `(n, δ, d) = (17, 5, 17)` equals `2^18 * 81^17`.
3. **Exact `HasDerivAt` Trajectory Lifting (`newtonian_lifts_to_jetFlow17`, `0 sorry`):**
   Every collision-free planar four-body Newtonian trajectory lifts smoothly along `(a, b)` to an
   integral curve `γ : ℝ → Fin 17 → ℝ` of `jetFlow17MvPoly` (covering collinear states as well,
   since only `z₀(t) ≠ z₃(t)` is used to orient the frame) along which `jetInertia17MvPoly`
   evaluates identically to `(G² M) (I(q(t)) - I₀)`.
4. **Reduction to Binyamini's Multiplicity Theorem (`upper_jet_stabilization_of_binyamini17`):**
   Reduces the domain-specific `FourBodyJetClosure.upper_jet_stabilization` hypothesis to the
   general autonomous polynomial-ODE multiplicity theorem (`BinyaminiPolyJetBound17`,
   Binyamini 2016, *arXiv:1406.1858*, Corollary 1).
-/

namespace Saari

open scoped BigOperators
open Finset Set MvPolynomial

/-! ## 1. The 17-Variable Polynomial Vector Field and Quadratic Inertia Observable -/

/-- Enumeration of the 6 unordered body pairs `(i, j)` (`i < j`) of `Fin 4`. -/
def jetPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Symmetric lookup into coordinates `11..16` of `Fin 17` for the reciprocal distance `r_{ij}`. -/
def jetRecipIdx (i j : Fin 4) : Fin 17 :=
  match i, j with
  | 0, 1 | 1, 0 => 11
  | 0, 2 | 2, 0 => 12
  | 0, 3 | 3, 0 => 13
  | 1, 2 | 2, 1 => 14
  | 1, 3 | 3, 1 => 15
  | 2, 3 | 3, 2 => 16
  | _, _ => 11

/-- First frame coordinate `(xᵢ)₁` of `qᵢ - q₃` (`x₀ = (ℓ, 0)`, `x₃ = (0, 0)`). -/
noncomputable def jetPos1 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 3
  | 3 => 0

/-- Second frame coordinate `(xᵢ)₂` of `qᵢ - q₃` (`x₀ = (ℓ, 0)`, `x₃ = (0, 0)`). -/
noncomputable def jetPos2 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => 0
  | 1 => X 2
  | 2 => X 4
  | 3 => 0

/-- First frame coordinate `(yᵢ)₁` of `vᵢ - v₃` (`y₃ = (0, 0)`). -/
noncomputable def jetVel1 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => X 5
  | 1 => X 7
  | 2 => X 9
  | 3 => 0

/-- Second frame coordinate `(yᵢ)₂` of `vᵢ - v₃` (`y₃ = (0, 0)`). -/
noncomputable def jetVel2 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => X 6
  | 1 => X 8
  | 2 => X 10
  | 3 => 0

/-- Polynomial reciprocal mutual distance `r_{ij}`. -/
noncomputable def jetRecip (i j : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  X (jetRecipIdx i j)

/-- Rotating-frame angular velocity polynomial `ω = r₀₃ (y₀)₂` (`main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetOmega : MvPolynomial (Fin 17) ℝ :=
  X 13 * X 6

/-- First frame component `(aᵢ)₁ = ∑_{j ≠ i} mⱼ r_{ij}³ ((xⱼ)₁ - (xᵢ)₁)` of the `G = 1`
Newtonian acceleration (`main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetAccel1 (m : Fin 4 → ℝ) (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  ∑ j ∈ univ.erase i, C (m j) * jetRecip i j ^ 3 * (jetPos1 j - jetPos1 i)

/-- Second frame component `(aᵢ)₂ = ∑_{j ≠ i} mⱼ r_{ij}³ ((xⱼ)₂ - (xᵢ)₂)` of the `G = 1`
Newtonian acceleration (`main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetAccel2 (m : Fin 4 → ℝ) (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  ∑ j ∈ univ.erase i, C (m j) * jetRecip i j ^ 3 * (jetPos2 j - jetPos2 i)

/-- Polynomial derivative `-r_{ij}³ ((xⱼ - xᵢ) · (yⱼ - yᵢ))` of `r_{ij}` (`main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetRecipDeriv (i j : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  -(jetRecip i j ^ 3 *
    ((jetPos1 j - jetPos1 i) * (jetVel1 j - jetVel1 i) +
      (jetPos2 j - jetPos2 i) * (jetVel2 j - jetVel2 i)))

/-- The 17-component autonomous polynomial vector field in `ℝ[X₀, …, X₁₆]` governing the planar
four-body problem in the body-1/body-4 rotating frame (`manuscript/main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetFlow17MvPoly (m : Fin 4 → ℝ) (k : Fin 17) : MvPolynomial (Fin 17) ℝ :=
  match k.val with
  | 0 => X 5
  | 1 => X 7 + jetOmega * X 2
  | 2 => X 8 - jetOmega * X 1
  | 3 => X 9 + jetOmega * X 4
  | 4 => X 10 - jetOmega * X 3
  | 5 => jetAccel1 m 0 - jetAccel1 m 3 + jetOmega * X 6
  | 6 => jetAccel2 m 0 - jetAccel2 m 3 - jetOmega * X 5
  | 7 => jetAccel1 m 1 - jetAccel1 m 3 + jetOmega * X 8
  | 8 => jetAccel2 m 1 - jetAccel2 m 3 - jetOmega * X 7
  | 9 => jetAccel1 m 2 - jetAccel1 m 3 + jetOmega * X 10
  | 10 => jetAccel2 m 2 - jetAccel2 m 3 - jetOmega * X 9
  | 11 => jetRecipDeriv 0 1
  | 12 => jetRecipDeriv 0 2
  | 13 => jetRecipDeriv 0 3
  | 14 => jetRecipDeriv 1 2
  | 15 => jetRecipDeriv 1 3
  | _ => jetRecipDeriv 2 3

/-- Quadratic inertia observable `P = ∑_{i < j} mᵢ mⱼ |xⱼ - xᵢ|² - M I₀` in the 17-variable
rotating frame (`manuscript/main.tex` Section `sec:finite-inertia-order`). -/
noncomputable def jetInertia17MvPoly (m : Fin 4 → ℝ) (I₀ : ℝ) : MvPolynomial (Fin 17) ℝ :=
  (∑ e : Fin 6, C (m (jetPair e).1 * m (jetPair e).2) *
    ((jetPos1 (jetPair e).2 - jetPos1 (jetPair e).1) ^ 2 +
      (jetPos2 (jetPair e).2 - jetPos2 (jetPair e).1) ^ 2)) -
    C (totalMass m * I₀)

/-! ## 2. Total-Degree Bounds and Binyamini's Multiplicity Formula -/

private lemma totalDegree_jetPos1_le (i : Fin 4) : (jetPos1 i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [jetPos1, totalDegree_X]

private lemma totalDegree_jetPos2_le (i : Fin 4) : (jetPos2 i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [jetPos2, totalDegree_X]

private lemma totalDegree_jetVel1_le (i : Fin 4) : (jetVel1 i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [jetVel1, totalDegree_X]

private lemma totalDegree_jetVel2_le (i : Fin 4) : (jetVel2 i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [jetVel2, totalDegree_X]

private lemma totalDegree_jetOmega_le : jetOmega.totalDegree ≤ 2 := by
  unfold jetOmega
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private lemma totalDegree_jetAccel1_le (m : Fin 4 → ℝ) (i : Fin 4) :
    (jetAccel1 m i).totalDegree ≤ 4 := by
  unfold jetAccel1
  refine totalDegree_finsetSum_le fun j _ => ?_
  have h1 : (C (m j) * jetRecip i j ^ 3).totalDegree ≤ 3 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, jetRecip, totalDegree_X_pow]
  have h2 : (jetPos1 j - jetPos1 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetPos1_le j) (totalDegree_jetPos1_le i))
  exact (totalDegree_mul _ _).trans (by omega)

private lemma totalDegree_jetAccel2_le (m : Fin 4 → ℝ) (i : Fin 4) :
    (jetAccel2 m i).totalDegree ≤ 4 := by
  unfold jetAccel2
  refine totalDegree_finsetSum_le fun j _ => ?_
  have h1 : (C (m j) * jetRecip i j ^ 3).totalDegree ≤ 3 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, jetRecip, totalDegree_X_pow]
  have h2 : (jetPos2 j - jetPos2 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetPos2_le j) (totalDegree_jetPos2_le i))
  exact (totalDegree_mul _ _).trans (by omega)

private lemma totalDegree_jetRecipDeriv_le (i j : Fin 4) :
    (jetRecipDeriv i j).totalDegree ≤ 5 := by
  unfold jetRecipDeriv
  rw [totalDegree_neg]
  have hr3 : (jetRecip i j ^ 3).totalDegree = 3 := by rw [jetRecip, totalDegree_X_pow]
  have hp1 : (jetPos1 j - jetPos1 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetPos1_le j) (totalDegree_jetPos1_le i))
  have hv1 : (jetVel1 j - jetVel1 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetVel1_le j) (totalDegree_jetVel1_le i))
  have hp2 : (jetPos2 j - jetPos2 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetPos2_le j) (totalDegree_jetPos2_le i))
  have hv2 : (jetVel2 j - jetVel2 i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_jetVel2_le j) (totalDegree_jetVel2_le i))
  have hm1 : ((jetPos1 j - jetPos1 i) * (jetVel1 j - jetVel1 i)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by omega)
  have hm2 : ((jetPos2 j - jetPos2 i) * (jetVel2 j - jetVel2 i)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by omega)
  have hsum : ((jetPos1 j - jetPos1 i) * (jetVel1 j - jetVel1 i) +
      (jetPos2 j - jetPos2 i) * (jetVel2 j - jetVel2 i)).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le hm1 hm2)
  exact (totalDegree_mul _ _).trans (by omega)

private lemma totalDegree_omega_mul_X_le (s : Fin 17) :
    (jetOmega * X s).totalDegree ≤ 3 := by
  refine (totalDegree_mul _ _).trans ?_
  have hω := totalDegree_jetOmega_le
  rw [totalDegree_X]
  omega

/-- **Vector-Field Degree Bound (`manuscript/main.tex` Section `sec:finite-inertia-order`, `0 sorry`):**
Every component of the 17-variable rotating-frame vector field `jetFlow17MvPoly m` has total
degree at most `5` (`δ = 5`). -/
theorem jetFlow17MvPoly_totalDegree_le_five (m : Fin 4 → ℝ) (k : Fin 17) :
    (jetFlow17MvPoly m k).totalDegree ≤ 5 := by
  fin_cases k <;> simp only [jetFlow17MvPoly]
  · rw [totalDegree_X]; omega
  · exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]; omega)
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega)
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]; omega)
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega)
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel1_le m 0).trans (by omega))
        ((totalDegree_jetAccel1_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel2_le m 0).trans (by omega))
        ((totalDegree_jetAccel2_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel1_le m 1).trans (by omega))
        ((totalDegree_jetAccel1_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel2_le m 1).trans (by omega))
        ((totalDegree_jetAccel2_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel1_le m 2).trans (by omega))
        ((totalDegree_jetAccel1_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le
        ((totalDegree_jetAccel2_le m 2).trans (by omega))
        ((totalDegree_jetAccel2_le m 3).trans (by omega))))
      ((totalDegree_omega_mul_X_le _).trans (by omega)))
  · exact totalDegree_jetRecipDeriv_le 0 1
  · exact totalDegree_jetRecipDeriv_le 0 2
  · exact totalDegree_jetRecipDeriv_le 0 3
  · exact totalDegree_jetRecipDeriv_le 1 2
  · exact totalDegree_jetRecipDeriv_le 1 3
  · exact totalDegree_jetRecipDeriv_le 2 3

/-- **Observable Degree Bound (`manuscript/main.tex` Section `sec:finite-inertia-order`, `0 sorry`):**
The rotating-frame inertia observable `jetInertia17MvPoly m I₀` has total degree at most `2`
(and hence `≤ 17 = n`, satisfying `d ≥ n - 1` in Binyamini's Corollary 1). -/
theorem jetInertia17MvPoly_totalDegree_le_two (m : Fin 4 → ℝ) (I₀ : ℝ) :
    (jetInertia17MvPoly m I₀).totalDegree ≤ 2 := by
  unfold jetInertia17MvPoly
  refine (totalDegree_sub_C_le _ _).trans ?_
  refine totalDegree_finsetSum_le fun e _ => ?_
  have hp1 : ((jetPos1 (jetPair e).2 - jetPos1 (jetPair e).1) ^ 2).totalDegree ≤ 2 := by
    refine (totalDegree_pow _ 2).trans ?_
    have h : (jetPos1 (jetPair e).2 - jetPos1 (jetPair e).1).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans
        (max_le (totalDegree_jetPos1_le (jetPair e).2) (totalDegree_jetPos1_le (jetPair e).1))
    omega
  have hp2 : ((jetPos2 (jetPair e).2 - jetPos2 (jetPair e).1) ^ 2).totalDegree ≤ 2 := by
    refine (totalDegree_pow _ 2).trans ?_
    have h : (jetPos2 (jetPair e).2 - jetPos2 (jetPair e).1).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans
        (max_le (totalDegree_jetPos2_le (jetPair e).2) (totalDegree_jetPos2_le (jetPair e).1))
    omega
  have hsum : ((jetPos1 (jetPair e).2 - jetPos1 (jetPair e).1) ^ 2 +
      (jetPos2 (jetPair e).2 - jetPos2 (jetPair e).1) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le hp1 hp2)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact hsum

/-- Arithmetic verification of Binyamini's multiplicity bound (`manuscript/main.tex` Section `sec:finite-inertia-order`):
for `(n, δ, d) = (17, 5, 17)` (`d ≥ n - 1 = 16`),
`2 ^ (n + 1) * (d + (n - 1) * (δ - 1)) ^ n = 2 ^ 18 * 81 ^ 17`. -/
theorem binyamini_four_body_bound_eq :
    2 ^ (17 + 1) * (17 + (17 - 1) * (5 - 1)) ^ 17 = 2 ^ 18 * 81 ^ 17 := by
  rfl

/-! ## 3. Lifting Collision-Free Newtonian Trajectories to `ℝ¹⁷` -/

/-- Unit direction vector `u(t) = (z₀(t) - z₃(t)) / ‖z₀(t) - z₃(t)‖ ∈ ℂ` from body 4 to body 1. -/
noncomputable def jetFrameAxis (z : ℝ → Fin 4 → ℂ) (t : ℝ) : ℂ :=
  (((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (z t 0 - z t 3)

/-- The 17-component rotating-frame lift `γ(t) : Fin 17 → ℝ` of a complex four-body curve `(z, w)`. -/
noncomputable def jetCurveC (z w : ℝ → Fin 4 → ℂ) (t : ℝ) (k : Fin 17) : ℝ :=
  let u := jetFrameAxis z t
  match k.val with
  | 0 => ‖z t 0 - z t 3‖
  | 1 => dotC u (z t 1 - z t 3)
  | 2 => wedgeC u (z t 1 - z t 3)
  | 3 => dotC u (z t 2 - z t 3)
  | 4 => wedgeC u (z t 2 - z t 3)
  | 5 => dotC u (w t 0 - w t 3)
  | 6 => wedgeC u (w t 0 - w t 3)
  | 7 => dotC u (w t 1 - w t 3)
  | 8 => wedgeC u (w t 1 - w t 3)
  | 9 => dotC u (w t 2 - w t 3)
  | 10 => wedgeC u (w t 2 - w t 3)
  | 11 => (‖z t 1 - z t 0‖)⁻¹
  | 12 => (‖z t 2 - z t 0‖)⁻¹
  | 13 => (‖z t 3 - z t 0‖)⁻¹
  | 14 => (‖z t 2 - z t 1‖)⁻¹
  | 15 => (‖z t 3 - z t 1‖)⁻¹
  | _ => (‖z t 3 - z t 2‖)⁻¹

private lemma jetFrameAxis_norm {z : ℝ → Fin 4 → ℂ} {t : ℝ} (hne : z t 0 ≠ z t 3) :
    ‖jetFrameAxis z t‖ = 1 := by
  have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold jetFrameAxis
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

private lemma jetFrameAxis_dot_self {z : ℝ → Fin 4 → ℂ} {t : ℝ} (hne : z t 0 ≠ z t 3) :
    dotC (jetFrameAxis z t) (jetFrameAxis z t) = 1 := by
  rw [dotC_self_eq_norm_sq, jetFrameAxis_norm hne, one_pow]

private lemma aeval_jetPos1 {z w : ℝ → Fin 4 → ℂ} {t : ℝ} (hne : z t 0 ≠ z t 3) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetPos1 i) = dotC (jetFrameAxis z t) (z t i - z t 3) := by
  have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  fin_cases i
  · simp only [Fin.zero_eta, jetPos1, aeval_X]
    dsimp [jetCurveC, jetFrameAxis]
    have hd : dotC ((((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (z t 0 - z t 3)) (z t 0 - z t 3) =
        (‖z t 0 - z t 3‖)⁻¹ * dotC (z t 0 - z t 3) (z t 0 - z t 3) := by
      unfold dotC; simp; ring
    rw [hd, dotC_self_eq_norm_sq]
    field_simp [hpos.ne']
  · simp [jetPos1, aeval_X, jetCurveC]
  · simp [jetPos1, aeval_X, jetCurveC]
  · simp [jetPos1, dotC]

private lemma aeval_jetPos2 (z w : ℝ → Fin 4 → ℂ) (t : ℝ) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetPos2 i) = wedgeC (jetFrameAxis z t) (z t i - z t 3) := by
  fin_cases i
  · simp only [Fin.zero_eta, jetPos2, map_zero]
    dsimp [jetFrameAxis]
    have hw := wedgeC_real_mul_both ((‖z t 0 - z t 3‖)⁻¹) 1 (z t 0 - z t 3) (z t 0 - z t 3)
    simp only [Complex.ofReal_one, one_mul, mul_one, wedgeC_self, mul_zero] at hw
    exact hw.symm
  · simp [jetPos2, aeval_X, jetCurveC]
  · simp [jetPos2, aeval_X, jetCurveC]
  · simp [jetPos2, wedgeC]

private lemma aeval_jetVel1 (z w : ℝ → Fin 4 → ℂ) (t : ℝ) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetVel1 i) = dotC (jetFrameAxis z t) (w t i - w t 3) := by
  fin_cases i
  · simp [jetVel1, aeval_X, jetCurveC]
  · simp [jetVel1, aeval_X, jetCurveC]
  · simp [jetVel1, aeval_X, jetCurveC]
  · simp [jetVel1, dotC]

private lemma aeval_jetVel2 (z w : ℝ → Fin 4 → ℂ) (t : ℝ) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetVel2 i) = wedgeC (jetFrameAxis z t) (w t i - w t 3) := by
  fin_cases i
  · simp [jetVel2, aeval_X, jetCurveC]
  · simp [jetVel2, aeval_X, jetCurveC]
  · simp [jetVel2, aeval_X, jetCurveC]
  · simp [jetVel2, wedgeC]

private lemma aeval_jetRecip (z w : ℝ → Fin 4 → ℂ) (t : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    aeval (jetCurveC z w t) (jetRecip i j) = (‖z t j - z t i‖)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [jetRecip, jetRecipIdx, jetCurveC] <;> rw [norm_sub_rev]

private lemma dotC_sub_right (u a b : ℂ) :
    dotC u (a - b) = dotC u a - dotC u b := by
  unfold dotC; simp; ring

private lemma wedgeC_sub_right (u a b : ℂ) :
    wedgeC u (a - b) = wedgeC u a - wedgeC u b := by
  unfold wedgeC; simp; ring

private lemma wedgeC_real_I_mul_left (ω : ℝ) (u v : ℂ) :
    wedgeC ((ω : ℂ) * Complex.I * u) v = -ω * dotC u v := by
  unfold dotC wedgeC; simp; ring

private lemma aeval_jetAccel1 {z w : ℝ → Fin 4 → ℂ} {t : ℝ} (m : Fin 4 → ℝ)
    (hne : z t 0 ≠ z t 3) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetAccel1 m i) =
      dotC (jetFrameAxis z t) (newtonianAccelC 1 m (z t) i) := by
  unfold jetAccel1
  rw [map_sum, newtonianAccelC_eq_sum, dotC_sum_real_mul]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  simp only [map_mul, map_pow, map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_jetRecip z w t hij, aeval_jetPos1 hne, one_mul]
  have hdiff : z t j - z t i = (z t j - z t 3) - (z t i - z t 3) := by ring
  rw [← dotC_sub_right, ← hdiff, inv_pow, div_eq_mul_inv]

private lemma aeval_jetAccel2 (z w : ℝ → Fin 4 → ℂ) (t : ℝ) (m : Fin 4 → ℝ) (i : Fin 4) :
    aeval (jetCurveC z w t) (jetAccel2 m i) =
      wedgeC (jetFrameAxis z t) (newtonianAccelC 1 m (z t) i) := by
  unfold jetAccel2
  rw [map_sum, newtonianAccelC_eq_sum, wedgeC_sum_real_mul]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  simp only [map_mul, map_pow, map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_jetRecip z w t hij, aeval_jetPos2, one_mul]
  have hdiff : z t j - z t i = (z t j - z t 3) - (z t i - z t 3) := by ring
  rw [← wedgeC_sub_right, ← hdiff, inv_pow, div_eq_mul_inv]

private lemma hasDerivAt_jetFrameAxis {z w : ℝ → Fin 4 → ℂ} {t : ℝ}
    (hne : z t 0 ≠ z t 3)
    (hd0 : HasDerivAt (fun s => z s 0) (w t 0) t)
    (hd3 : HasDerivAt (fun s => z s 3) (w t 3) t) :
    HasDerivAt (jetFrameAxis z)
      (((aeval (jetCurveC z w t) jetOmega : ℝ) : ℂ) * Complex.I * jetFrameAxis z t) t := by
  let δ : ℝ → ℂ := fun s => z s 0 - z s 3
  let δ' : ℂ := w t 0 - w t 3
  have hd_δ : HasDerivAt δ δ' t := hd0.sub hd3
  have hδ_ne : δ t ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < ‖δ t‖ := norm_pos_iff.mpr hδ_ne
  have hinv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_norm_inv hd_δ hδ_ne)
  have hmul : HasDerivAt (jetFrameAxis z) _ t :=
    (hinv.mul hd_δ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hω_eq : aeval (jetCurveC z w t) jetOmega = wedgeC (δ t) δ' / ‖δ t‖ ^ 2 := by
    unfold jetOmega
    simp [jetCurveC, jetFrameAxis, δ, δ', norm_sub_rev (z t 3) (z t 0)]
    have hw := wedgeC_real_mul_both ((‖z t 0 - z t 3‖)⁻¹) 1 (z t 0 - z t 3) (w t 0 - w t 3)
    simp only [Complex.ofReal_one, mul_one, one_mul, Complex.ofReal_inv] at hw
    rw [hw, div_eq_mul_inv, ← inv_pow]
    ring
  have hdec := complex_decomp (δ t) δ'
  rw [dotC_self_eq_norm_sq] at hdec
  have hderiv_eq : (Complex.ofRealCLM (-dotC (δ t) δ' / ‖δ t‖ ^ 3) * δ t +
      (⇑Complex.ofRealCLM ∘ fun s => (‖δ s‖)⁻¹) t * δ') =
      (((aeval (jetCurveC z w t) jetOmega : ℝ) : ℂ) * Complex.I * jetFrameAxis z t) := by
    rw [hω_eq]
    dsimp [jetFrameAxis, δ, δ'] at hdec ⊢
    have hpos_c : (‖z t 0 - z t 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    apply mul_left_cancel₀ (pow_ne_zero 3 hpos_c)
    have hmul_dec : (‖z t 0 - z t 3‖ : ℂ) ^ 3 *
        (((-dotC (z t 0 - z t 3) (w t 0 - w t 3) / ‖z t 0 - z t 3‖ ^ 3 : ℝ) : ℂ) *
          (z t 0 - z t 3) +
          (((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (w t 0 - w t 3)) =
        -((dotC (z t 0 - z t 3) (w t 0 - w t 3) : ℝ) : ℂ) * (z t 0 - z t 3) +
          (((‖z t 0 - z t 3‖ ^ 2 : ℝ) : ℂ) * (w t 0 - w t 3)) := by
      push_cast
      field_simp [hpos_c]
    rw [hmul_dec, hdec]
    push_cast
    field_simp [hpos_c]
    ring
  rwa [hderiv_eq] at hmul

/-- Along any configuration with `z t 0 ≠ z t 3`, `jetInertia17MvPoly m I₀` evaluates at
`jetCurveC z w t` to `totalMass m * (momentOfInertiaC m (z t) - I₀)`. -/
theorem aeval_jetInertia17MvPoly {z w : ℝ → Fin 4 → ℂ} {t : ℝ} {m : Fin 4 → ℝ}
    (hm : ∀ i, 0 < m i) (hne : z t 0 ≠ z t 3) (I₀ : ℝ) :
    aeval (jetCurveC z w t) (jetInertia17MvPoly m I₀) =
      totalMass m * (momentOfInertiaC m (z t) - I₀) := by
  have hM_ne : totalMass m ≠ 0 := (totalMass_pos hm).ne'
  let z₀ : Fin 4 → ℂ := fun i => z t i - centerOfMassC m (z t)
  have hcent0 : centerOfMassC m z₀ = 0 := by
    unfold centerOfMassC z₀
    have hMc : (totalMass m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_ne
    have hsum : (∑ i, (m i : ℂ) * (z t i - centerOfMassC m (z t))) =
        (∑ i, (m i : ℂ) * z t i) - (∑ i, (m i : ℂ)) * centerOfMassC m (z t) := by
      rw [sum_mul]; rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
    have htm : (∑ i, (m i : ℂ)) = (totalMass m : ℂ) := by unfold totalMass; push_cast; rfl
    rw [hsum, htm]
    unfold centerOfMassC
    rw [mul_inv_cancel_left₀ hMc, sub_self, mul_zero]
  have hI_eq : momentOfInertiaC m z₀ = momentOfInertiaC m (z t) := by
    unfold momentOfInertiaC
    dsimp only
    rw [hcent0]
    simp [z₀]
  have hlag := weighted_lagrange_identity hM_ne hcent0
  rw [hI_eq] at hlag
  have hdiff_z₀ : ∀ i j, ‖z₀ j - z₀ i‖ = ‖z t j - z t i‖ := fun i j => by
    dsimp [z₀]; congr 1; ring
  simp_rw [hdiff_z₀] at hlag
  have hsum6 : (∑ e : Fin 6,
      m (jetPair e).1 * m (jetPair e).2 *
        ‖z t (jetPair e).2 - z t (jetPair e).1‖ ^ 2) =
      totalMass m * momentOfInertiaC m (z t) := by
    rw [Fin.sum_univ_four] at hlag
    simp only [Fin.sum_univ_four] at hlag
    have hn10 : ‖z t 0 - z t 1‖ = ‖z t 1 - z t 0‖ := norm_sub_rev _ _
    have hn20 : ‖z t 0 - z t 2‖ = ‖z t 2 - z t 0‖ := norm_sub_rev _ _
    have hn30 : ‖z t 0 - z t 3‖ = ‖z t 3 - z t 0‖ := norm_sub_rev _ _
    have hn21 : ‖z t 1 - z t 2‖ = ‖z t 2 - z t 1‖ := norm_sub_rev _ _
    have hn31 : ‖z t 1 - z t 3‖ = ‖z t 3 - z t 1‖ := norm_sub_rev _ _
    have hn32 : ‖z t 2 - z t 3‖ = ‖z t 3 - z t 2‖ := norm_sub_rev _ _
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_add, hn10, hn20, hn30, hn21, hn31, hn32] at hlag
    rw [Fin.sum_univ_six]
    dsimp only [jetPair]
    simp
    linarith
  unfold jetInertia17MvPoly
  simp only [map_sub, map_sum, map_mul, map_add, map_pow, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, aeval_jetPos1 hne, aeval_jetPos2]
  have hterm : ∀ e : Fin 6,
      (dotC (jetFrameAxis z t) (z t (jetPair e).2 - z t 3) -
          dotC (jetFrameAxis z t) (z t (jetPair e).1 - z t 3)) ^ 2 +
        (wedgeC (jetFrameAxis z t) (z t (jetPair e).2 - z t 3) -
          wedgeC (jetFrameAxis z t) (z t (jetPair e).1 - z t 3)) ^ 2 =
      ‖z t (jetPair e).2 - z t (jetPair e).1‖ ^ 2 := by
    intro e
    rw [← dotC_sub_right, ← wedgeC_sub_right]
    have hd : (z t (jetPair e).2 - z t 3) - (z t (jetPair e).1 - z t 3) =
        z t (jetPair e).2 - z t (jetPair e).1 := by ring
    rw [hd, dotC_sq_add_wedgeC_sq, jetFrameAxis_dot_self hne, one_mul, dotC_self_eq_norm_sq]
  simp_rw [hterm]
  rw [hsum6]
  ring

/-- **Rotating-Frame Polynomial ODE Lifting Theorem (`manuscript/main.tex` Section `sec:finite-inertia-order`, `0 sorry`):**
Every collision-free planar four-body Newtonian trajectory `(q, v)` on `(a, b)` lifts to a curve
`γ : ℝ → Fin 17 → ℝ` solving the degree-`≤ 5` polynomial ODE
`γ'(t) = (jetFlow17MvPoly (G • m))(γ(t))` on `(a, b)`, along which the degree-`≤ 2` polynomial
`jetInertia17MvPoly (G • m) (G * I₀)` evaluates identically to
`(G² * totalMass m) * (momentOfInertia m (q t) - I₀)`. -/
theorem newtonian_lifts_to_jetFlow17
    {G : ℝ} {m : Fin 4 → ℝ} {a b : ℝ} {q v : ℝ → Fin 4 → Plane}
    (hSol : IsNewtonianSolution G m a b q v) (I₀ : ℝ) :
    let m' : Fin 4 → ℝ := fun i => G * m i
    let z : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (q t i)
    let w : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (v t i)
    let γ : ℝ → Fin 17 → ℝ := jetCurveC z w
    (∀ t ∈ Ioo a b, ∀ k : Fin 17,
      HasDerivAt (fun s => γ s k) (aeval (γ t) (jetFlow17MvPoly m' k)) t) ∧
    (∀ t ∈ Ioo a b,
      aeval (γ t) (jetInertia17MvPoly m' (G * I₀)) =
        G ^ 2 * totalMass m * (momentOfInertia m (q t) - I₀)) := by
  intro m' z w γ
  let Ψ := planeEquivComplex.toContinuousLinearEquiv
  have hSolC : IsNewtonianSolutionC G m a b z w := by
    refine ⟨hSol.hab, hSol.hG, hSol.hm, ?_, ?_, ?_⟩
    · intro t ht i j hij
      exact hSol.collisionFree t ht (planeEquivComplex.injective hij)
    · intro t ht i
      exact ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_pos t ht i)
    · intro t ht i
      have hd := ContinuousLinearMap.hasFDerivAt (Ψ : Plane →L[ℝ] ℂ) |>.comp_hasDerivAt t
        (hSol.hasDeriv_vel t ht i)
      have hacc : (Ψ : Plane →L[ℝ] ℂ) (newtonianAccel G m (q t) i) =
          newtonianAccelC G m (z t) i :=
        planeEquivComplex_newtonianAccel G m (q t) i
      rw [← hacc]
      exact hd
  obtain ⟨hSol1, _, hI_scale, _, _⟩ := unit_gravity_reduction hSolC
  refine ⟨?_, ?_⟩
  · intro t ht k
    have hcoll := hSol1.collisionFree t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq => absurd (hcoll heq) (by decide)
    have hd_z : ∀ i : Fin 4, HasDerivAt (fun s => z s i) (w t i) t := hSol1.hasDeriv_pos t ht
    have hd_w : ∀ i : Fin 4, HasDerivAt (fun s => w s i) (newtonianAccelC 1 m' (z t) i) t :=
      hSol1.hasDeriv_vel t ht
    let ω_t : ℝ := aeval (γ t) jetOmega
    have hd_u : HasDerivAt (jetFrameAxis z)
        ((ω_t : ℂ) * Complex.I * jetFrameAxis z t) t :=
      hasDerivAt_jetFrameAxis hne03 (hd_z 0) (hd_z 3)
    have hdot_pos : ∀ b : Fin 4,
        HasDerivAt (fun s => dotC (jetFrameAxis z s) (z s b - z s 3))
          (dotC (jetFrameAxis z t) (w t b - w t 3) +
            ω_t * wedgeC (jetFrameAxis z t) (z t b - z t 3)) t := by
      intro b
      have hd : HasDerivAt (fun s => dotC (jetFrameAxis z s) (z s b - z s 3)) _ t :=
        hasDerivAt_dotC hd_u ((hd_z b).sub (hd_z 3))
      rw [dotC_real_I_mul_left] at hd
      exact hd.congr_deriv (by ring)
    have hwedge_pos : ∀ b : Fin 4,
        HasDerivAt (fun s => wedgeC (jetFrameAxis z s) (z s b - z s 3))
          (wedgeC (jetFrameAxis z t) (w t b - w t 3) -
            ω_t * dotC (jetFrameAxis z t) (z t b - z t 3)) t := by
      intro b
      have hd : HasDerivAt (fun s => wedgeC (jetFrameAxis z s) (z s b - z s 3)) _ t :=
        hasDerivAt_wedgeC hd_u ((hd_z b).sub (hd_z 3))
      rw [wedgeC_real_I_mul_left] at hd
      exact hd.congr_deriv (by ring)
    have hdot_vel : ∀ b : Fin 4,
        HasDerivAt (fun s => dotC (jetFrameAxis z s) (w s b - w s 3))
          (aeval (γ t) (jetAccel1 m' b) - aeval (γ t) (jetAccel1 m' 3) +
            ω_t * wedgeC (jetFrameAxis z t) (w t b - w t 3)) t := by
      intro b
      have hd : HasDerivAt (fun s => dotC (jetFrameAxis z s) (w s b - w s 3)) _ t :=
        hasDerivAt_dotC hd_u ((hd_w b).sub (hd_w 3))
      rw [dotC_real_I_mul_left, dotC_sub_right,
          ← aeval_jetAccel1 (w := w) m' hne03 b,
          ← aeval_jetAccel1 (w := w) m' hne03 3] at hd
      exact hd.congr_deriv (by dsimp only [γ]; ring)
    have hwedge_vel : ∀ b : Fin 4,
        HasDerivAt (fun s => wedgeC (jetFrameAxis z s) (w s b - w s 3))
          (aeval (γ t) (jetAccel2 m' b) - aeval (γ t) (jetAccel2 m' 3) -
            ω_t * dotC (jetFrameAxis z t) (w t b - w t 3)) t := by
      intro b
      have hd : HasDerivAt (fun s => wedgeC (jetFrameAxis z s) (w s b - w s 3)) _ t :=
        hasDerivAt_wedgeC hd_u ((hd_w b).sub (hd_w 3))
      rw [wedgeC_real_I_mul_left, wedgeC_sub_right, ← aeval_jetAccel2 z w t m' b,
          ← aeval_jetAccel2 z w t m' 3] at hd
      exact hd.congr_deriv (by dsimp only [γ]; ring)
    have hrecip_deriv : ∀ {i j : Fin 4}, i ≠ j →
        HasDerivAt (fun s => (‖z s j - z s i‖)⁻¹) (aeval (γ t) (jetRecipDeriv i j)) t := by
      intro i j hij
      have hne_ij : z t j - z t i ≠ 0 := sub_ne_zero.mpr fun heq => hij (hcoll heq).symm
      have hd : HasDerivAt (fun s => (‖z s j - z s i‖)⁻¹) _ t :=
        hasDerivAt_norm_inv ((hd_z j).sub (hd_z i)) hne_ij
      refine hd.congr_deriv ?_
      dsimp only [γ, jetRecipDeriv]
      simp only [map_neg, map_mul, map_pow, map_add, map_sub,
        aeval_jetRecip z w t hij, aeval_jetPos1 hne03, aeval_jetPos2,
        aeval_jetVel1, aeval_jetVel2]
      rw [← dotC_sub_right, ← dotC_sub_right, ← wedgeC_sub_right, ← wedgeC_sub_right]
      have hsub_z : (z t j - z t 3) - (z t i - z t 3) = z t j - z t i := by ring
      have hsub_w : (w t j - w t 3) - (w t i - w t 3) = w t j - w t i := by ring
      rw [hsub_z, hsub_w]
      have hu2 := jetFrameAxis_dot_self hne03
      have horth : dotC (jetFrameAxis z t) (z t j - z t i) *
            dotC (jetFrameAxis z t) (w t j - w t i) +
          wedgeC (jetFrameAxis z t) (z t j - z t i) *
            wedgeC (jetFrameAxis z t) (w t j - w t i) =
          dotC (z t j - z t i) (w t j - w t i) := by
        unfold dotC at hu2 ⊢
        unfold wedgeC
        linear_combination
          ((z t j - z t i).re * (w t j - w t i).re +
            (z t j - z t i).im * (w t j - w t i).im) * hu2
      rw [horth, inv_pow]
      ring
    fin_cases k
    · -- k = 0: ‖z s 0 - z s 3‖
      have hδ_ne : z t 0 - z t 3 ≠ 0 := sub_ne_zero.mpr hne03
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr hδ_ne
      have hd_δ := (hd_z 0).sub (hd_z 3)
      have hsq : HasDerivAt (fun s => ‖z s 0 - z s 3‖ ^ 2)
          (2 * dotC (z t 0 - z t 3) (w t 0 - w t 3)) t := by
        have hd : HasDerivAt (fun s => dotC (z s 0 - z s 3) (z s 0 - z s 3)) _ t :=
          hasDerivAt_dotC hd_δ hd_δ
        have hfn : (fun s => dotC (z s 0 - z s 3) (z s 0 - z s 3)) =
            fun s => ‖z s 0 - z s 3‖ ^ 2 :=
          funext fun s => dotC_self_eq_norm_sq _
        have hdv : dotC (w t 0 - w t 3) (z t 0 - z t 3) +
            dotC (z t 0 - z t 3) (w t 0 - w t 3) =
            2 * dotC (z t 0 - z t 3) (w t 0 - w t 3) := by
          rw [dotC_comm (w t 0 - w t 3)]; ring
        rw [hfn, hdv] at hd
        exact hd
      have hsqrt := hsq.sqrt (sq_pos_of_pos hpos).ne'
      have hfn : (fun s => Real.sqrt (‖z s 0 - z s 3‖ ^ 2)) = fun s => γ s 0 :=
        funext fun s => Real.sqrt_sq (norm_nonneg _)
      rw [hfn, Real.sqrt_sq hpos.le] at hsqrt
      refine hsqrt.congr_deriv ?_
      simp only [jetFlow17MvPoly, aeval_X]
      dsimp [γ, jetCurveC, jetFrameAxis]
      have hd_lin : dotC ((((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (z t 0 - z t 3)) (w t 0 - w t 3) =
          (‖z t 0 - z t 3‖)⁻¹ * dotC (z t 0 - z t 3) (w t 0 - w t 3) := by
        unfold dotC; simp; ring
      rw [hd_lin, inv_eq_one_div]
      field_simp [hpos.ne']
      exact (mul_div_cancel₀ _ hpos.ne').symm
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hdot_pos 1
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hwedge_pos 1
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hdot_pos 2
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hwedge_pos 2
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hdot_vel 0
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hwedge_vel 0
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hdot_vel 1
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hwedge_vel 1
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hdot_vel 2
    · simpa [jetFlow17MvPoly, γ, jetCurveC, ω_t] using hwedge_vel 2
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (0 : Fin 4) ≠ 1 by decide)
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (0 : Fin 4) ≠ 2 by decide)
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (0 : Fin 4) ≠ 3 by decide)
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (1 : Fin 4) ≠ 2 by decide)
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (1 : Fin 4) ≠ 3 by decide)
    · simpa [jetFlow17MvPoly, γ, jetCurveC] using hrecip_deriv (show (2 : Fin 4) ≠ 3 by decide)
  · intro t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq =>
      absurd (hSol1.collisionFree t ht heq) (by decide)
    rw [aeval_jetInertia17MvPoly hSol1.hm hne03 (G * I₀), hI_scale (z t)]
    have hIq : momentOfInertiaC m (z t) = momentOfInertia m (q t) :=
      planeEquivComplex_momentOfInertia m (q t)
    have hM_scale : totalMass m' = G * totalMass m := by
      unfold totalMass m'; rw [← mul_sum]
    rw [hIq, hM_scale]
    ring

/-! ## 4. Reduction of `upper_jet_stabilization` to Binyamini's Multiplicity Bound -/

/-- **Binyamini's Polynomial-Vector-Field Trajectory Multiplicity Theorem in `ℝ¹⁷`
(Binyamini 2016, *arXiv:1406.1858*, Corollary 1; `manuscript/main.tex` Section `sec:finite-inertia-order`):**
For any autonomous polynomial vector field `V : Fin 17 → ℝ[X₀, …, X₁₆]` of degree at most `δ = 5`,
any polynomial observable `P ∈ ℝ[X₀, …, X₁₆]` of degree at most `d = 17` (`d ≥ n - 1 = 16`), and
any trajectory `γ : ℝ → Fin 17 → ℝ` solving `γ'(t) = V(γ(t))` on `(a, b)`, if `P(γ(t₀)) = 0` and
all iterated time derivatives of `t ↦ P(γ(t))` at `t₀ ∈ (a, b)` up to order
`2^(17 + 1) * (17 + 16 * 4)^17 = 2^18 * 81^17` vanish, then `P(γ(t)) = 0` across all `t ∈ (a, b)`.
(When `V(γ(t₀)) = 0`, `γ` is constant by ODE uniqueness; when `V(γ(t₀)) ≠ 0`, Binyamini's
Corollary 1 bounds any finite vanishing multiplicity at `t₀` by `2^18 * 81^17`, and real-analyticity
propagates local vanishing across the connected interval `(a, b)`.) -/
def BinyaminiPolyJetBound17 : Prop :=
  ∀ (a b : ℝ) (V : Fin 17 → MvPolynomial (Fin 17) ℝ) (P : MvPolynomial (Fin 17) ℝ)
    (γ : ℝ → Fin 17 → ℝ) (t₀ : ℝ),
    (∀ k : Fin 17, (V k).totalDegree ≤ 5) →
    P.totalDegree ≤ 17 →
    (∀ t ∈ Ioo a b, ∀ k : Fin 17, HasDerivAt (fun s => γ s k) (aeval (γ t) (V k)) t) →
    t₀ ∈ Ioo a b →
    aeval (γ t₀) P = 0 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 18 * 81 ^ 17 →
      iteratedDeriv k (fun s => aeval (γ s) P) t₀ = 0) →
    ∀ t ∈ Ioo a b, aeval (γ t) P = 0

/-- **Polynomial-ODE Reduction of Upper Jet Stabilization (`manuscript/main.tex` Section `sec:finite-inertia-order`,
`0 sorry`):**
`BinyaminiPolyJetBound17` directly implies the four-body inertia jet stabilization property
`FourBodyJetClosure.upper_jet_stabilization` at order `2^18 * 81^17`. -/
theorem upper_jet_stabilization_of_binyamini17
    (hBin : BinyaminiPolyJetBound17)
    (G : ℝ) (m : Fin 4 → ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane)
    (hSol : IsNewtonianSolution G m a b q v)
    (hJet : ∃ t₀ ∈ Ioo a b, HasVanishingInertiaJet m (2 ^ 18 * 81 ^ 17) t₀ q) :
    HasConstantMomentOfInertia m a b q := by
  rcases hJet with ⟨t₀, ht₀, hVan⟩
  let I₀ : ℝ := momentOfInertia m (q t₀)
  let m' : Fin 4 → ℝ := fun i => G * m i
  let z : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (q t i)
  let w : ℝ → Fin 4 → ℂ := fun t i => planeEquivComplex (v t i)
  let γ : ℝ → Fin 17 → ℝ := jetCurveC z w
  obtain ⟨hd_γ, hP_eval⟩ := newtonian_lifts_to_jetFlow17 hSol I₀
  have hdeg_V : ∀ k : Fin 17, (jetFlow17MvPoly m' k).totalDegree ≤ 5 :=
    jetFlow17MvPoly_totalDegree_le_five m'
  have hdeg_P : (jetInertia17MvPoly m' (G * I₀)).totalDegree ≤ 17 :=
    (jetInertia17MvPoly_totalDegree_le_two m' (G * I₀)).trans (by omega)
  have hP0 : aeval (γ t₀) (jetInertia17MvPoly m' (G * I₀)) = 0 := by
    rw [hP_eval t₀ ht₀]
    dsimp [I₀]
    ring
  let c₁ : ℝ := G ^ 2 * totalMass m
  have hc₁_pos : 0 < c₁ := mul_pos (sq_pos_of_pos hSol.hG) (totalMass_pos hSol.hm)
  have hP_jet : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 18 * 81 ^ 17 →
      iteratedDeriv k (fun s => aeval (γ s) (jetInertia17MvPoly m' (G * I₀))) t₀ = 0 := by
    intro k hk1 hkN
    have hev : (fun s => aeval (γ s) (jetInertia17MvPoly m' (G * I₀))) =ᶠ[nhds t₀]
        fun s => -(c₁ * I₀) + c₁ * momentOfInertia m (q s) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht₀, ?_⟩
      intro s hs
      dsimp only [γ, m', z, w]
      rw [hP_eval s hs]
      dsimp [c₁]
      ring
    rw [(hev.iteratedDeriv k).self_of_nhds,
        iteratedDeriv_const_add (by omega) (-(c₁ * I₀)),
        iteratedDeriv_const_mul_field c₁ (fun s => momentOfInertia m (q s)),
        hVan k hk1 hkN, mul_zero]
  have hzero := hBin a b (jetFlow17MvPoly m') (jetInertia17MvPoly m' (G * I₀)) γ t₀
    hdeg_V hdeg_P hd_γ ht₀ hP0 hP_jet
  refine ⟨I₀, fun t ht => ?_⟩
  have ht_eq := hzero t ht
  rw [hP_eval t ht] at ht_eq
  have hsub : momentOfInertia m (q t) - I₀ = 0 :=
    (mul_eq_zero.mp ht_eq).resolve_left hc₁_pos.ne'
  linarith

/-! ## 5. Unconditional Equilibrium Uniqueness & Non-Singular Binyamini Reduction (`0 sorry`)

In `manuscript/main.tex` Section `sec:diameter-condition` (and Binyamini 2016, *arXiv:1406.1858*, Corollary 1),
Binyamini's trajectory multiplicity bound applies at **non-singular points** `V(γ(t₀)) ≠ 0`, while
singular points `V(γ(t₀)) = 0` are stationary equilibria `γ(t) = γ(t₀)` by autonomous polynomial
ODE uniqueness. Below we prove `polyFlow_const_of_equilibrium` unconditionally via Grönwall's
inequality (`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`), strictly refining the external
jet assumption from `BinyaminiPolyJetBound17` to `BinyaminiNonSingularJetBound17`. -/

private lemma aeval_lipschitz_at_point {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin n → ℝ, ‖x - x₀‖ ≤ R →
      |aeval x p - aeval x₀ p| ≤ K * ‖x - x₀‖ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, le_rfl, fun x _ => by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨Kp, hKp, hp⟩
    rcases ihq with ⟨Kq, hKq, hq⟩
    refine ⟨Kp + Kq, add_nonneg hKp hKq, fun x hx => ?_⟩
    have hsplit : aeval x (p + q) - aeval x₀ (p + q) =
        (aeval x p - aeval x₀ p) + (aeval x q - aeval x₀ q) := by
      simp only [map_add]; ring
    rw [hsplit, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))
  | mul_X p i ihp =>
    rcases ihp with ⟨Kp, hKp, hp⟩
    let M : ℝ := ‖x₀‖ + R
    have hM_nonneg : 0 ≤ M := add_nonneg (norm_nonneg x₀) hR
    refine ⟨Kp * M + |aeval x₀ p|,
      add_nonneg (mul_nonneg hKp hM_nonneg) (abs_nonneg _), fun x hx => ?_⟩
    have hxi_diff : |x i - x₀ i| ≤ ‖x - x₀‖ := norm_le_pi_norm (x - x₀) i
    have hxi_bound : |x i| ≤ M := by
      have htri : |x i| ≤ |x₀ i| + |x i - x₀ i| := by
        simpa using abs_add_le (x₀ i) (x i - x₀ i)
      have hx0_le : |x₀ i| ≤ ‖x₀‖ := norm_le_pi_norm x₀ i
      linarith
    have hsplit : aeval x (p * X i) - aeval x₀ (p * X i) =
        (aeval x p - aeval x₀ p) * x i + aeval x₀ p * (x i - x₀ i) := by
      simp only [map_mul, aeval_X]; ring
    rw [hsplit]
    calc |(aeval x p - aeval x₀ p) * x i + aeval x₀ p * (x i - x₀ i)|
      _ ≤ |(aeval x p - aeval x₀ p) * x i| + |aeval x₀ p * (x i - x₀ i)| := abs_add_le _ _
      _ = |aeval x p - aeval x₀ p| * |x i| + |aeval x₀ p| * |x i - x₀ i| := by
            rw [abs_mul, abs_mul]
      _ ≤ (Kp * ‖x - x₀‖) * M + |aeval x₀ p| * ‖x - x₀‖ :=
            add_le_add
              (mul_le_mul (hp x hx) hxi_bound (abs_nonneg _)
                (mul_nonneg hKp (norm_nonneg _)))
              (mul_le_mul_of_nonneg_left hxi_diff (abs_nonneg _))
      _ = (Kp * M + |aeval x₀ p|) * ‖x - x₀‖ := by ring

private lemma polyVec_norm_le_of_equilibrium {n : ℕ}
    (V : Fin n → MvPolynomial (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (heq : ∀ k : Fin n, aeval x₀ (V k) = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin n → ℝ, ‖x - x₀‖ ≤ R →
      ‖fun k : Fin n => aeval x (V k)‖ ≤ K * ‖x - x₀‖ := by
  classical
  let K_of : Fin n → ℝ := fun k => Classical.choose (aeval_lipschitz_at_point (V k) x₀ R hR)
  have hK_spec : ∀ k : Fin n, 0 ≤ K_of k ∧ ∀ x : Fin n → ℝ, ‖x - x₀‖ ≤ R →
      |aeval x (V k) - aeval x₀ (V k)| ≤ K_of k * ‖x - x₀‖ :=
    fun k => Classical.choose_spec (aeval_lipschitz_at_point (V k) x₀ R hR)
  let K : ℝ := ∑ k : Fin n, K_of k
  have hK_nonneg : 0 ≤ K := sum_nonneg fun k _ => (hK_spec k).1
  refine ⟨K, hK_nonneg, fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nonneg (norm_nonneg _))).mpr fun k => ?_
  have hk_le : K_of k ≤ K := single_le_sum (fun j _ => (hK_spec j).1) (mem_univ k)
  have hval : ‖aeval x (V k)‖ = |aeval x (V k) - aeval x₀ (V k)| := by
    rw [Real.norm_eq_abs, heq k, sub_zero]
  rw [hval]
  exact ((hK_spec k).2 x hx).trans (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _))

private lemma polyFlow_const_forward {n : ℕ} {a b : ℝ}
    {V : Fin n → MvPolynomial (Fin n) ℝ} {γ : ℝ → Fin n → ℝ} {t₀ : ℝ}
    (hd : ∀ t ∈ Ioo a b, ∀ k : Fin n, HasDerivAt (fun s => γ s k) (aeval (γ t) (V k)) t)
    (ht₀ : t₀ ∈ Ioo a b) (heq : ∀ k : Fin n, aeval (γ t₀) (V k) = 0)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hle : t₀ ≤ t₁) :
    γ t₁ = γ t₀ := by
  have hsub_Ioo : Icc t₀ t₁ ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  let f : ℝ → Fin n → ℝ := fun s => γ s - γ t₀
  let f' : ℝ → Fin n → ℝ := fun s k => aeval (γ s) (V k)
  have hf_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivAt f (f' s) s := by
    intro s hs
    have hd_γ : HasDerivAt γ (f' s) s :=
      hasDerivAt_pi.mpr fun k => hd s (hsub_Ioo hs) k
    simpa [f] using hd_γ.sub_const (γ t₀)
  have hf_cont : ContinuousOn f (Icc t₀ t₁) :=
    fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  let R : ℝ := max C 0
  have hR_nonneg : 0 ≤ R := le_max_right C 0
  have hf_R : ∀ s ∈ Icc t₀ t₁, ‖f s‖ ≤ R :=
    fun s hs => (hC s hs).trans (le_max_left C 0)
  obtain ⟨K, _, hK_bound⟩ := polyVec_norm_le_of_equilibrium V (γ t₀) heq R hR_nonneg
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf_cont
    (fun s hs => (hf_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (sub_self (γ t₀))
    (fun s hs => hK_bound (γ s) (hf_R s ⟨hs.1, hs.2.le⟩))
    t₁ ⟨hle, le_rfl⟩
  exact sub_eq_zero.mp hzero

/-- **Autonomous Polynomial-ODE Equilibrium Uniqueness (`manuscript/main.tex` Section `sec:diameter-condition`,
`0 sorry`):**
For any autonomous polynomial vector field `V : Fin n → ℝ[X₀, …, X_{n-1}]` and any trajectory
`γ : ℝ → Fin n → ℝ` solving `γ'(t) = V(γ(t))` on `(a, b)`, if `V(γ(t₀)) = 0` at some `t₀ ∈ (a, b)`,
then `γ(t) = γ(t₀)` for all `t ∈ (a, b)`. -/
theorem polyFlow_const_of_equilibrium {n : ℕ} {a b : ℝ}
    {V : Fin n → MvPolynomial (Fin n) ℝ} {γ : ℝ → Fin n → ℝ} {t₀ : ℝ}
    (hd : ∀ t ∈ Ioo a b, ∀ k : Fin n, HasDerivAt (fun s => γ s k) (aeval (γ t) (V k)) t)
    (ht₀ : t₀ ∈ Ioo a b) (heq : ∀ k : Fin n, aeval (γ t₀) (V k) = 0) :
    ∀ t ∈ Ioo a b, γ t = γ t₀ := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact polyFlow_const_forward hd ht₀ heq ht hle
  · let γ_rev : ℝ → Fin n → ℝ := fun s => γ (-s)
    let V_rev : Fin n → MvPolynomial (Fin n) ℝ := fun k => -V k
    have hd_rev : ∀ s ∈ Ioo (-b) (-a), ∀ k : Fin n,
        HasDerivAt (fun u => γ_rev u k) (aeval (γ_rev s) (V_rev k)) s := by
      intro s hs k
      have hms : -s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hcomp := (hd (-s) hms k).comp s (hasDerivAt_id s).neg
      refine hcomp.congr_deriv ?_
      dsimp only [γ_rev, V_rev]
      rw [map_neg]
      ring
    have ht₀_rev : -t₀ ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht₀.2, neg_lt_neg ht₀.1⟩
    have ht_rev : -t ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
    have heq_rev : ∀ k : Fin n, aeval (γ_rev (-t₀)) (V_rev k) = 0 := by
      intro k
      dsimp only [γ_rev, V_rev]
      rw [neg_neg, map_neg, heq k, neg_zero]
    have hrev := polyFlow_const_forward hd_rev ht₀_rev heq_rev ht_rev (neg_le_neg hle)
    simpa [γ_rev] using hrev

/-- **Non-Singular Binyamini Polynomial-ODE Trajectory Multiplicity Theorem in `ℝ¹⁷`
(Binyamini 2016, *arXiv:1406.1858*, Corollary 1; `manuscript/main.tex` Section `sec:finite-inertia-order`):**
Matches Binyamini's Corollary 1 literally by requiring `t₀` to be a **non-singular** point of the
vector field (`∃ k : Fin 17, aeval (γ t₀) (V k) ≠ 0`). Singular points `V(γ(t₀)) = 0` are
discharged unconditionally in Lean via `polyFlow_const_of_equilibrium`. -/
def BinyaminiNonSingularJetBound17 : Prop :=
  ∀ (a b : ℝ) (V : Fin 17 → MvPolynomial (Fin 17) ℝ) (P : MvPolynomial (Fin 17) ℝ)
    (γ : ℝ → Fin 17 → ℝ) (t₀ : ℝ),
    (∀ k : Fin 17, (V k).totalDegree ≤ 5) →
    P.totalDegree ≤ 17 →
    (∀ t ∈ Ioo a b, ∀ k : Fin 17, HasDerivAt (fun s => γ s k) (aeval (γ t) (V k)) t) →
    t₀ ∈ Ioo a b →
    (∃ k : Fin 17, aeval (γ t₀) (V k) ≠ 0) →
    aeval (γ t₀) P = 0 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 18 * 81 ^ 17 →
      iteratedDeriv k (fun s => aeval (γ s) P) t₀ = 0) →
    ∀ t ∈ Ioo a b, aeval (γ t) P = 0

/-- **Reduction from Full `BinyaminiPolyJetBound17` to Non-Singular Points (`0 sorry`):**
Combines `polyFlow_const_of_equilibrium` (`V(γ(t₀)) = 0`) with `BinyaminiNonSingularJetBound17`
(`V(γ(t₀)) ≠ 0`) to establish `BinyaminiPolyJetBound17`. -/
theorem binyaminiPolyJetBound17_of_nonSingular
    (hNonSing : BinyaminiNonSingularJetBound17) :
    BinyaminiPolyJetBound17 := by
  intro a b V P γ t₀ hdegV hdegP hd ht₀ hP0 hjet
  by_cases hsing : ∃ k : Fin 17, aeval (γ t₀) (V k) ≠ 0
  · exact hNonSing a b V P γ t₀ hdegV hdegP hd ht₀ hsing hP0 hjet
  · have hsing' : ∀ k : Fin 17, aeval (γ t₀) (V k) = 0 :=
      fun k => Classical.not_not.mp fun hne => hsing ⟨k, hne⟩
    have hconst := polyFlow_const_of_equilibrium hd ht₀ hsing'
    intro t ht
    rw [hconst t ht, hP0]

/-- **Upper Jet Stabilization from Non-Singular Binyamini Bound (`0 sorry`):**
Discharges equilibrium points via `polyFlow_const_of_equilibrium` and reduces four-body inertia
jet stabilization directly to `BinyaminiNonSingularJetBound17`. -/
theorem upper_jet_stabilization_of_nonSingular_binyamini17
    (hNonSing : BinyaminiNonSingularJetBound17) :
    ∀ (G : ℝ) (m : Fin 4 → ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
      IsNewtonianSolution G m a b q v →
      (∃ t₀ ∈ Ioo a b, HasVanishingInertiaJet m (2 ^ 18 * 81 ^ 17) t₀ q) →
      HasConstantMomentOfInertia m a b q :=
  upper_jet_stabilization_of_binyamini17 (binyaminiPolyJetBound17_of_nonSingular hNonSing)

end Saari
