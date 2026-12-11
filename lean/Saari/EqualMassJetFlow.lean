import Saari.EqualMassHaar
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Equal-Mass `d = 3` Base II: Unit-Mass 17-Variable Rotating-Frame Polynomial Jet Flow, Lie-Derivative Tower, & Kinetic-Potential Degree-`n` Homogenization (`0 sorry`)

Unit-mass (`m = (1, 1, 1, 1)`) specialization of the jet flow of `Saari/JetFlow.lean`, kept in
`namespace Saari.EqualMass` because `jetPos1`, `jetRecipIdx`, `jetFrameAxis`, `jetCurveC` exist in
`namespace Saari` with mass-general signatures. `0 sorry` and `0` custom axioms:
1. **`unit_inertia_lifts_to_jetFlow17` (`0 sorry`):**
   Every centered unit-inertia unit-mass `Fin 4` Newtonian trajectory `(z, w)` on `(a, b)` lifts
   smoothly to an integral curve `γ = jetCurveC z w : ℝ → Fin 17 → ℝ` of the autonomous degree-`≤ 5`
   polynomial vector field `jetFlow17 : Fin 17 → MvPolynomial (Fin 17) ℝ`, along which:
   - `aeval (γ t) jetInertia17 = 0`,
   - `aeval (γ t) jetKineticSum6 = 4 * aeval (γ t) jetPotential6` (`2T = U`), and
   - `0 < aeval (γ t) jetKineticSum6` (`jetVelVecC z w t ≠ 0`).
2. **`aeval_jetInertiaDeriv_eq_zero` (`0 sorry`):**
   Multivariate polynomial chain rule (`hasDerivAt_aeval_mvPoly`) proving that all iterated Lie
   derivatives `jetInertiaDeriv n = (polyLieDeriv jetFlow17)^[n] jetInertia17` vanish identically
   along `γ(t)` for every `n : ℕ` and `t ∈ Ioo a b`.
3. **`homogJetPoly_isHomogeneous` & `aeval_homogJetPoly_on_trajectory` (`0 sorry`):**
   Splits `MvPolynomial (Fin 17) ℝ` into `A[v₀, ..., v₅]` (`A = MvPolynomial (Fin 11) ℂ` in the 11
   rotating-frame shape + reciprocal-distance variables), proves exact velocity-degree parity
   `velDeg ≤ n ∧ velDeg % 2 = n % 2` for all `n : ℕ`, and constructs the degree-`n` homogeneous
   kinetic-potential polynomials `homogJetPoly n : MvPolynomial (Fin 6) (MvPolynomial (Fin 11) ℂ)`
   vanishing at `jetVelVecC z w t ∈ ℂ⁶ \ {0}` for all `t ∈ Ioo a b`.
4. **`homogJetPoly_zero_dichotomy` (`0 sorry`):**
   At any complex shape specialization `ev : MvPolynomial (Fin 11) ℂ →ₐ[ℂ] ℂ` with `ev U_A ≠ 0`, any
   common projective velocity root `v ∈ ℂ⁶ \ {0}` of `homogJetPoly 1 .. homogJetPoly N` either:
   - has zero bilinear kinetic square `(ev Q)(v) = 0` (`B = 0`) and annihilates the top-degree
     pieces `homogeneousComponent n (splitJet17Hom (jetInertiaDeriv n))` for `1 ≤ n ≤ N`, OR
   - rescales over algebraically closed `ℂ` to `v' = λ • v ∈ ℂ⁶ \ {0}` satisfying the affine virial
     constraint `(ev Q)(v') = 4 * ev U_A` AND annihilating all unhomogenized Lie-derivative
     polynomials `splitJet17Hom (jetInertiaDeriv n)` for `1 ≤ n ≤ N`.
-/

namespace Saari.EqualMass

open scoped BigOperators
open Finset Set

/-! ## 1. Rotating-Frame Complex Identities & 17-Variable Polynomial Vector Field -/

private lemma dotC_real_I_mul_left (ω : ℝ) (u v : ℂ) :
    dotC ((ω : ℂ) * Complex.I * u) v = ω * wedgeC u v := by
  unfold dotC wedgeC; simp; ring

private lemma wedgeC_real_I_mul_left (ω : ℝ) (u v : ℂ) :
    wedgeC ((ω : ℂ) * Complex.I * u) v = -ω * dotC u v := by
  unfold dotC wedgeC; simp; ring

private lemma wedgeC_real_mul_both (a b : ℝ) (u v : ℂ) :
    wedgeC ((a : ℂ) * u) ((b : ℂ) * v) = a * b * wedgeC u v := by
  unfold wedgeC; simp; ring

private lemma dotC_sq_add_wedgeC_sq (u v : ℂ) :
    (dotC u v) ^ 2 + (wedgeC u v) ^ 2 = dotC u u * dotC v v := by
  unfold dotC wedgeC; ring

private lemma complex_decomp (z w : ℂ) :
    ((dotC z z : ℝ) : ℂ) * w =
      ((dotC z w : ℝ) : ℂ) * z + ((wedgeC z w : ℝ) : ℂ) * Complex.I * z := by
  apply Complex.ext <;> (unfold dotC wedgeC; simp; ring)

private lemma dotC_sub_right (u a b : ℂ) :
    dotC u (a - b) = dotC u a - dotC u b := by
  unfold dotC; simp; ring

private lemma wedgeC_sub_right (u a b : ℂ) :
    wedgeC u (a - b) = wedgeC u a - wedgeC u b := by
  unfold wedgeC; simp; ring

/-- Index into coordinates `11..16` of `Fin 17` for the reciprocal distance of `(i, j)`. -/
def jetRecipIdx (i j : Fin 4) : Fin 17 :=
  match i, j with
  | 0, 1 | 1, 0 => 11
  | 0, 2 | 2, 0 => 12
  | 0, 3 | 3, 0 => 13
  | 1, 2 | 2, 1 => 14
  | 1, 3 | 3, 1 => 15
  | 2, 3 | 3, 2 => 16
  | _, _ => 11

noncomputable def jetPos1 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 1
  | 2 => MvPolynomial.X 3
  | 3 => 0

noncomputable def jetPos2 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => 0
  | 1 => MvPolynomial.X 2
  | 2 => MvPolynomial.X 4
  | 3 => 0

noncomputable def jetVel1 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => MvPolynomial.X 5
  | 1 => MvPolynomial.X 7
  | 2 => MvPolynomial.X 9
  | 3 => 0

noncomputable def jetVel2 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  match i with
  | 0 => MvPolynomial.X 6
  | 1 => MvPolynomial.X 8
  | 2 => MvPolynomial.X 10
  | 3 => 0

noncomputable def jetRecip (i j : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.X (jetRecipIdx i j)

noncomputable def jetOmega : MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.X 13 * MvPolynomial.X 6

noncomputable def jetAccel1 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  ∑ j ∈ univ.erase i, jetRecip i j ^ 3 * (jetPos1 j - jetPos1 i)

noncomputable def jetAccel2 (i : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  ∑ j ∈ univ.erase i, jetRecip i j ^ 3 * (jetPos2 j - jetPos2 i)

noncomputable def jetRecipDeriv (i j : Fin 4) : MvPolynomial (Fin 17) ℝ :=
  -(jetRecip i j ^ 3 *
    ((jetPos1 j - jetPos1 i) * (jetVel1 j - jetVel1 i) +
      (jetPos2 j - jetPos2 i) * (jetVel2 j - jetVel2 i)))

/-- Autonomous 17-variable unit-mass rotating-frame polynomial vector field (`G = 1, m = 1`). -/
noncomputable def jetFlow17 : Fin 17 → MvPolynomial (Fin 17) ℝ
  | 0 => MvPolynomial.X 5
  | 1 => MvPolynomial.X 7 + jetOmega * MvPolynomial.X 2
  | 2 => MvPolynomial.X 8 - jetOmega * MvPolynomial.X 1
  | 3 => MvPolynomial.X 9 + jetOmega * MvPolynomial.X 4
  | 4 => MvPolynomial.X 10 - jetOmega * MvPolynomial.X 3
  | 5 => jetAccel1 0 - jetAccel1 3 + jetOmega * MvPolynomial.X 6
  | 6 => jetAccel2 0 - jetAccel2 3 - jetOmega * MvPolynomial.X 5
  | 7 => jetAccel1 1 - jetAccel1 3 + jetOmega * MvPolynomial.X 8
  | 8 => jetAccel2 1 - jetAccel2 3 - jetOmega * MvPolynomial.X 7
  | 9 => jetAccel1 2 - jetAccel1 3 + jetOmega * MvPolynomial.X 10
  | 10 => jetAccel2 2 - jetAccel2 3 - jetOmega * MvPolynomial.X 9
  | 11 => jetRecipDeriv 0 1
  | 12 => jetRecipDeriv 0 2
  | 13 => jetRecipDeriv 0 3
  | 14 => jetRecipDeriv 1 2
  | 15 => jetRecipDeriv 1 3
  | 16 => jetRecipDeriv 2 3
  | ⟨_ + 17, h⟩ => absurd h (by omega)

/-- Unit-inertia observable `∑_{e : Fin 6} |x_{j_e} - x_{i_e}|² - 4` in `ℝ[X₀..X₁₆]`. -/
noncomputable def jetInertia17 : MvPolynomial (Fin 17) ℝ :=
  (∑ e : Fin 6,
    ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) ^ 2 +
      (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) ^ 2)) -
    MvPolynomial.C 4

/-- Quadratic relative-velocity kinetic sum `∑_{e : Fin 6} |y_{j_e} - y_{i_e}|² = 4 * (2T)`. -/
noncomputable def jetKineticSum6 : MvPolynomial (Fin 17) ℝ :=
  ∑ e : Fin 6,
    ((jetVel1 (sqDistPair e).2 - jetVel1 (sqDistPair e).1) ^ 2 +
      (jetVel2 (sqDistPair e).2 - jetVel2 (sqDistPair e).1) ^ 2)

/-- Potential sum `∑_{e : Fin 6} r_e = U` in `ℝ[X₀..X₁₆]`. -/
noncomputable def jetPotential6 : MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.X 11 + MvPolynomial.X 12 + MvPolynomial.X 13 +
    MvPolynomial.X 14 + MvPolynomial.X 15 + MvPolynomial.X 16

/-! ## 2. Trajectory Lifting & Virial Kinetic-Potential Evaluation -/

noncomputable def jetFrameAxis (z : Fin 4 → ℂ) : ℂ :=
  (((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)

noncomputable def jetStateC (z w : Fin 4 → ℂ) : Fin 17 → ℝ
  | 0 => ‖z 0 - z 3‖
  | 1 => dotC (jetFrameAxis z) (z 1 - z 3)
  | 2 => wedgeC (jetFrameAxis z) (z 1 - z 3)
  | 3 => dotC (jetFrameAxis z) (z 2 - z 3)
  | 4 => wedgeC (jetFrameAxis z) (z 2 - z 3)
  | 5 => dotC (jetFrameAxis z) (w 0 - w 3)
  | 6 => wedgeC (jetFrameAxis z) (w 0 - w 3)
  | 7 => dotC (jetFrameAxis z) (w 1 - w 3)
  | 8 => wedgeC (jetFrameAxis z) (w 1 - w 3)
  | 9 => dotC (jetFrameAxis z) (w 2 - w 3)
  | 10 => wedgeC (jetFrameAxis z) (w 2 - w 3)
  | 11 => (‖z 1 - z 0‖)⁻¹
  | 12 => (‖z 2 - z 0‖)⁻¹
  | 13 => (‖z 3 - z 0‖)⁻¹
  | 14 => (‖z 2 - z 1‖)⁻¹
  | 15 => (‖z 3 - z 1‖)⁻¹
  | 16 => (‖z 3 - z 2‖)⁻¹
  | ⟨_ + 17, h⟩ => absurd h (by omega)

noncomputable def jetCurveC (z w : ℝ → Fin 4 → ℂ) (t : ℝ) : Fin 17 → ℝ :=
  jetStateC (z t) (w t)

private lemma jetFrameAxis_norm {z : Fin 4 → ℂ} (hne : z 0 ≠ z 3) :
    ‖jetFrameAxis z‖ = 1 := by
  have hpos : 0 < ‖z 0 - z 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold jetFrameAxis
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

private lemma jetFrameAxis_dot_self {z : Fin 4 → ℂ} (hne : z 0 ≠ z 3) :
    dotC (jetFrameAxis z) (jetFrameAxis z) = 1 := by
  rw [dotC_self_eq_norm_sq, jetFrameAxis_norm hne, one_pow]

private lemma aeval_jetPos1 {z w : Fin 4 → ℂ} (hne : z 0 ≠ z 3) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetPos1 i) = dotC (jetFrameAxis z) (z i - z 3) := by
  have hpos : 0 < ‖z 0 - z 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  fin_cases i
  · simp only [Fin.zero_eta, jetPos1, MvPolynomial.aeval_X]
    dsimp [jetStateC, jetFrameAxis]
    have hd : dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 0 - z 3) =
        (‖z 0 - z 3‖)⁻¹ * dotC (z 0 - z 3) (z 0 - z 3) := by
      unfold dotC; simp; ring
    rw [hd, dotC_self_eq_norm_sq]
    field_simp [hpos.ne']
  · simp [jetPos1, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos1, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos1, dotC]

private lemma aeval_jetPos2 (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetPos2 i) = wedgeC (jetFrameAxis z) (z i - z 3) := by
  fin_cases i
  · simp only [Fin.zero_eta, jetPos2, map_zero]
    dsimp [jetFrameAxis]
    have hw := wedgeC_real_mul_both ((‖z 0 - z 3‖)⁻¹) 1 (z 0 - z 3) (z 0 - z 3)
    simp only [Complex.ofReal_one, one_mul, mul_one, wedgeC_self, mul_zero] at hw
    exact hw.symm
  · simp [jetPos2, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos2, MvPolynomial.aeval_X, jetStateC]
  · simp [jetPos2, wedgeC]

private lemma aeval_jetVel1 (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetVel1 i) = dotC (jetFrameAxis z) (w i - w 3) := by
  fin_cases i <;> simp [jetVel1, MvPolynomial.aeval_X, jetStateC, dotC]

private lemma aeval_jetVel2 (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetVel2 i) = wedgeC (jetFrameAxis z) (w i - w 3) := by
  fin_cases i <;> simp [jetVel2, MvPolynomial.aeval_X, jetStateC, wedgeC]

private lemma aeval_jetRecip (z w : Fin 4 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    MvPolynomial.aeval (jetStateC z w) (jetRecip i j) = (‖z j - z i‖)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [jetRecip, jetRecipIdx, jetStateC] <;> rw [norm_sub_rev]

private lemma aeval_jetAccel1 {z w : Fin 4 → ℂ} (hne : z 0 ≠ z 3) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetAccel1 i) =
      dotC (jetFrameAxis z) (newtonianAccelC 1 m4 z i) := by
  unfold jetAccel1
  rw [map_sum, newtonianAccelC_eq_sum, dotC_sum_real_mul]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  simp only [map_mul, map_pow, map_sub, aeval_jetRecip z w hij, aeval_jetPos1 hne, m4, one_mul]
  have hdiff : z j - z i = (z j - z 3) - (z i - z 3) := by ring
  rw [← dotC_sub_right, ← hdiff, inv_pow, div_eq_mul_inv, one_mul]

private lemma aeval_jetAccel2 (z w : Fin 4 → ℂ) (i : Fin 4) :
    MvPolynomial.aeval (jetStateC z w) (jetAccel2 i) =
      wedgeC (jetFrameAxis z) (newtonianAccelC 1 m4 z i) := by
  unfold jetAccel2
  rw [map_sum, newtonianAccelC_eq_sum, wedgeC_sum_real_mul]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  simp only [map_mul, map_pow, map_sub, aeval_jetRecip z w hij, aeval_jetPos2, m4, one_mul]
  have hdiff : z j - z i = (z j - z 3) - (z i - z 3) := by ring
  rw [← wedgeC_sub_right, ← hdiff, inv_pow, div_eq_mul_inv, one_mul]

private lemma hasDerivAt_jetFrameAxis {z w : ℝ → Fin 4 → ℂ} {t : ℝ}
    (hne : z t 0 ≠ z t 3)
    (hd0 : HasDerivAt (fun s => z s 0) (w t 0) t)
    (hd3 : HasDerivAt (fun s => z s 3) (w t 3) t) :
    HasDerivAt (fun s => jetFrameAxis (z s))
      (((MvPolynomial.aeval (jetCurveC z w t) jetOmega : ℝ) : ℂ) * Complex.I *
        jetFrameAxis (z t)) t := by
  let δ : ℝ → ℂ := fun s => z s 0 - z s 3
  let δ' : ℂ := w t 0 - w t 3
  have hd_δ : HasDerivAt δ δ' t := hd0.sub hd3
  have hδ_ne : δ t ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < ‖δ t‖ := norm_pos_iff.mpr hδ_ne
  have hinv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_norm_inv hd_δ hδ_ne)
  have hmul : HasDerivAt (fun s => jetFrameAxis (z s)) _ t :=
    (hinv.mul hd_δ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hω_eq : MvPolynomial.aeval (jetCurveC z w t) jetOmega =
      wedgeC (δ t) δ' / ‖δ t‖ ^ 2 := by
    unfold jetOmega
    simp [jetCurveC, jetStateC, jetFrameAxis, δ, δ', norm_sub_rev (z t 3) (z t 0)]
    have hw := wedgeC_real_mul_both ((‖z t 0 - z t 3‖)⁻¹) 1 (z t 0 - z t 3) (w t 0 - w t 3)
    simp only [Complex.ofReal_one, mul_one, one_mul, Complex.ofReal_inv] at hw
    rw [hw, div_eq_mul_inv, ← inv_pow]
    ring
  have hdec := complex_decomp (δ t) δ'
  rw [dotC_self_eq_norm_sq] at hdec
  have hderiv_eq : (Complex.ofRealCLM (-dotC (δ t) δ' / ‖δ t‖ ^ 3) * δ t +
      (⇑Complex.ofRealCLM ∘ fun s => (‖δ s‖)⁻¹) t * δ') =
      (((MvPolynomial.aeval (jetCurveC z w t) jetOmega : ℝ) : ℂ) * Complex.I *
        jetFrameAxis (z t)) := by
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
      push_cast; field_simp [hpos_c]
    rw [hmul_dec, hdec]
    push_cast; field_simp [hpos_c]; ring
  rwa [hderiv_eq] at hmul

theorem aeval_jetInertia17 {z w : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) (hne : z 0 ≠ z 3) :
    MvPolynomial.aeval (jetStateC z w) jetInertia17 = 4 * (momentOfInertiaC m4 z - 1) := by
  unfold jetInertia17
  simp only [map_sub, map_sum, map_add, map_pow, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, aeval_jetPos1 hne, aeval_jetPos2]
  have hterm : ∀ e : Fin 6,
      (dotC (jetFrameAxis z) (z (sqDistPair e).2 - z 3) -
          dotC (jetFrameAxis z) (z (sqDistPair e).1 - z 3)) ^ 2 +
        (wedgeC (jetFrameAxis z) (z (sqDistPair e).2 - z 3) -
          wedgeC (jetFrameAxis z) (z (sqDistPair e).1 - z 3)) ^ 2 =
      (distEdge z e) ^ 2 := by
    intro e
    rw [← dotC_sub_right, ← wedgeC_sub_right]
    have hd : (z (sqDistPair e).2 - z 3) - (z (sqDistPair e).1 - z 3) =
        z (sqDistPair e).2 - z (sqDistPair e).1 := by ring
    rw [hd, dotC_sq_add_wedgeC_sq, jetFrameAxis_dot_self hne, one_mul, dotC_self_eq_norm_sq]
    rfl
  simp_rw [hterm]
  rw [unit4_sum_sqDist_eq_four_inertia hc]
  ring

theorem aeval_jetKineticSum6 {z w : Fin 4 → ℂ} (hw_cent : centerOfMassC m4 w = 0)
    (hne : z 0 ≠ z 3) :
    MvPolynomial.aeval (jetStateC z w) jetKineticSum6 = 4 * (2 * kineticEnergyC m4 w) := by
  unfold jetKineticSum6
  simp only [map_sum, map_add, map_pow, map_sub, aeval_jetVel1, aeval_jetVel2]
  have hterm : ∀ e : Fin 6,
      (dotC (jetFrameAxis z) (w (sqDistPair e).2 - w 3) -
          dotC (jetFrameAxis z) (w (sqDistPair e).1 - w 3)) ^ 2 +
        (wedgeC (jetFrameAxis z) (w (sqDistPair e).2 - w 3) -
          wedgeC (jetFrameAxis z) (w (sqDistPair e).1 - w 3)) ^ 2 =
      (distEdge w e) ^ 2 := by
    intro e
    rw [← dotC_sub_right, ← wedgeC_sub_right]
    have hd : (w (sqDistPair e).2 - w 3) - (w (sqDistPair e).1 - w 3) =
        w (sqDistPair e).2 - w (sqDistPair e).1 := by ring
    rw [hd, dotC_sq_add_wedgeC_sq, jetFrameAxis_dot_self hne, one_mul, dotC_self_eq_norm_sq]
    rfl
  simp_rw [hterm]
  rw [unit4_sum_sqDist_eq_four_inertia hw_cent, unit4_inertia_eq hw_cent]
  unfold kineticEnergyC m4
  rw [Fin.sum_univ_four]
  simp only [one_mul]
  ring

theorem aeval_jetPotential6 (z w : Fin 4 → ℂ) :
    MvPolynomial.aeval (jetStateC z w) jetPotential6 = potentialEnergyC 1 m4 z := by
  unfold jetPotential6
  rw [unit4_potential_eq_sum_inv, Fin.sum_univ_six]
  simp only [map_add, MvPolynomial.aeval_X]
  dsimp [jetStateC, distEdge, sqDistPair, Matrix.cons_val]

/-- **Unit-Inertia 17-Variable Polynomial ODE Lifting Theorem (`0 sorry`):** -/
theorem unit_inertia_lifts_to_jetFlow17
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    (∀ t ∈ Ioo a b, ∀ k : Fin 17,
      HasDerivAt (fun s => jetCurveC z w s k)
        (MvPolynomial.aeval (jetCurveC z w t) (jetFlow17 k)) t) ∧
    (∀ t ∈ Ioo a b, MvPolynomial.aeval (jetCurveC z w t) jetInertia17 = 0) ∧
    (∀ t ∈ Ioo a b, MvPolynomial.aeval (jetCurveC z w t) jetKineticSum6 =
      4 * MvPolynomial.aeval (jetCurveC z w t) jetPotential6) ∧
    (∀ t ∈ Ioo a b, 0 < MvPolynomial.aeval (jetCurveC z w t) jetKineticSum6) := by
  obtain ⟨_, U0, hU0_pos, hU_const, h2T_const⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol hcent hI
  have hw_cent : ∀ t ∈ Ioo a b, centerOfMassC m4 (w t) = 0 := by
    intro t ht
    have hd_sum := (((hSol.hasDeriv_pos t ht 0).add (hSol.hasDeriv_pos t ht 1)).add
      (hSol.hasDeriv_pos t ht 2)).add (hSol.hasDeriv_pos t ht 3)
    have hconst0 : HasDerivAt (fun s => ((z s 0 + z s 1) + z s 2) + z s 3) 0 t := by
      have hfn : (fun s => ((z s 0 + z s 1) + z s 2) + z s 3) = fun _ => 0 :=
        funext fun s => unit4_center_sum_zero (hcent s)
      rw [hfn]
      exact hasDerivAt_const t 0
    have hw_sum := hd_sum.unique hconst0
    unfold centerOfMassC totalMass m4
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Complex.ofReal_one, one_mul]
    rw [show w t 0 + w t 1 + w t 2 + w t 3 = ((w t 0 + w t 1) + w t 2) + w t 3 by ring,
        hw_sum, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht k
    have hcoll := hSol.collisionFree t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq => absurd (hcoll heq) (by decide)
    have hd_z : ∀ i : Fin 4, HasDerivAt (fun s => z s i) (w t i) t := hSol.hasDeriv_pos t ht
    have hd_w : ∀ i : Fin 4, HasDerivAt (fun s => w s i) (newtonianAccelC 1 m4 (z t) i) t :=
      hSol.hasDeriv_vel t ht
    let ω_t : ℝ := MvPolynomial.aeval (jetCurveC z w t) jetOmega
    have hd_u : HasDerivAt (fun s => jetFrameAxis (z s))
        ((ω_t : ℂ) * Complex.I * jetFrameAxis (z t)) t :=
      hasDerivAt_jetFrameAxis hne03 (hd_z 0) (hd_z 3)
    have hdot_pos : ∀ idx : Fin 4,
        HasDerivAt (fun s => dotC (jetFrameAxis (z s)) (z s idx - z s 3))
          (dotC (jetFrameAxis (z t)) (w t idx - w t 3) +
            ω_t * wedgeC (jetFrameAxis (z t)) (z t idx - z t 3)) t := by
      intro idx
      have hd := hasDerivAt_dotC hd_u ((hd_z idx).sub (hd_z 3))
      rw [dotC_real_I_mul_left] at hd
      exact hd.congr_deriv (by dsimp; ring)
    have hwedge_pos : ∀ idx : Fin 4,
        HasDerivAt (fun s => wedgeC (jetFrameAxis (z s)) (z s idx - z s 3))
          (wedgeC (jetFrameAxis (z t)) (w t idx - w t 3) -
            ω_t * dotC (jetFrameAxis (z t)) (z t idx - z t 3)) t := by
      intro idx
      have hd := hasDerivAt_wedgeC hd_u ((hd_z idx).sub (hd_z 3))
      rw [wedgeC_real_I_mul_left] at hd
      exact hd.congr_deriv (by dsimp; ring)
    have hdot_vel : ∀ idx : Fin 4,
        HasDerivAt (fun s => dotC (jetFrameAxis (z s)) (w s idx - w s 3))
          (MvPolynomial.aeval (jetCurveC z w t) (jetAccel1 idx) -
            MvPolynomial.aeval (jetCurveC z w t) (jetAccel1 3) +
            ω_t * wedgeC (jetFrameAxis (z t)) (w t idx - w t 3)) t := by
      intro idx
      have hd := hasDerivAt_dotC hd_u ((hd_w idx).sub (hd_w 3))
      rw [dotC_real_I_mul_left, dotC_sub_right,
          ← aeval_jetAccel1 (w := w t) hne03 idx,
          ← aeval_jetAccel1 (w := w t) hne03 3] at hd
      exact hd.congr_deriv (by dsimp [jetCurveC]; ring)
    have hwedge_vel : ∀ idx : Fin 4,
        HasDerivAt (fun s => wedgeC (jetFrameAxis (z s)) (w s idx - w s 3))
          (MvPolynomial.aeval (jetCurveC z w t) (jetAccel2 idx) -
            MvPolynomial.aeval (jetCurveC z w t) (jetAccel2 3) -
            ω_t * dotC (jetFrameAxis (z t)) (w t idx - w t 3)) t := by
      intro idx
      have hd := hasDerivAt_wedgeC hd_u ((hd_w idx).sub (hd_w 3))
      rw [wedgeC_real_I_mul_left, wedgeC_sub_right,
          ← aeval_jetAccel2 (z t) (w t) idx,
          ← aeval_jetAccel2 (z t) (w t) 3] at hd
      exact hd.congr_deriv (by dsimp [jetCurveC]; ring)
    have hrecip_deriv : ∀ {i j : Fin 4}, i ≠ j →
        HasDerivAt (fun s => (‖z s j - z s i‖)⁻¹)
          (MvPolynomial.aeval (jetCurveC z w t) (jetRecipDeriv i j)) t := by
      intro i j hij
      have hne_ij : z t j - z t i ≠ 0 := sub_ne_zero.mpr fun heq => hij (hcoll heq).symm
      have hd := hasDerivAt_norm_inv ((hd_z j).sub (hd_z i)) hne_ij
      refine hd.congr_deriv ?_
      dsimp only [jetCurveC, jetRecipDeriv]
      simp only [map_neg, map_mul, map_pow, map_add, map_sub,
        aeval_jetRecip (z t) (w t) hij, aeval_jetPos1 hne03, aeval_jetPos2,
        aeval_jetVel1, aeval_jetVel2]
      rw [← dotC_sub_right, ← dotC_sub_right, ← wedgeC_sub_right, ← wedgeC_sub_right]
      have hsub_z : (z t j - z t 3) - (z t i - z t 3) = z t j - z t i := by ring
      have hsub_w : (w t j - w t 3) - (w t i - w t 3) = w t j - w t i := by ring
      rw [hsub_z, hsub_w]
      have hu2 := jetFrameAxis_dot_self hne03
      have horth : dotC (jetFrameAxis (z t)) (z t j - z t i) *
            dotC (jetFrameAxis (z t)) (w t j - w t i) +
          wedgeC (jetFrameAxis (z t)) (z t j - z t i) *
            wedgeC (jetFrameAxis (z t)) (w t j - w t i) =
          dotC (z t j - z t i) (w t j - w t i) := by
        unfold dotC at hu2 ⊢
        unfold wedgeC
        linear_combination
          ((z t j - z t i).re * (w t j - w t i).re +
            (z t j - z t i).im * (w t j - w t i).im) * hu2
      rw [horth, inv_pow, div_eq_mul_inv]; dsimp; ring
    fin_cases k
    · have hδ_ne : z t 0 - z t 3 ≠ 0 := sub_ne_zero.mpr hne03
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr hδ_ne
      let δ : ℝ → ℂ := fun s => z s 0 - z s 3
      have hd_δ : HasDerivAt δ (w t 0 - w t 3) t := (hd_z 0).sub (hd_z 3)
      have hsq : HasDerivAt (fun s => ‖z s 0 - z s 3‖ ^ 2)
          (2 * dotC (z t 0 - z t 3) (w t 0 - w t 3)) t := by
        have hd := hasDerivAt_dotC hd_δ hd_δ
        change HasDerivAt (fun s => dotC (z s 0 - z s 3) (z s 0 - z s 3))
          (dotC (w t 0 - w t 3) (z t 0 - z t 3) + dotC (z t 0 - z t 3) (w t 0 - w t 3)) t at hd
        have hfn : (fun s => dotC (z s 0 - z s 3) (z s 0 - z s 3)) =
            fun s => ‖z s 0 - z s 3‖ ^ 2 :=
          funext fun _ => dotC_self_eq_norm_sq _
        have hdv : dotC (w t 0 - w t 3) (z t 0 - z t 3) +
            dotC (z t 0 - z t 3) (w t 0 - w t 3) =
            2 * dotC (z t 0 - z t 3) (w t 0 - w t 3) := by
          rw [dotC_comm (w t 0 - w t 3)]; ring
        rwa [hfn, hdv] at hd
      have hsqrt := hsq.sqrt (sq_pos_of_pos hpos).ne'
      have hfn : (fun s => Real.sqrt (‖z s 0 - z s 3‖ ^ 2)) = fun s => jetCurveC z w s 0 :=
        funext fun _ => Real.sqrt_sq (norm_nonneg _)
      rw [hfn, Real.sqrt_sq hpos.le] at hsqrt
      refine hsqrt.congr_deriv ?_
      simp only [jetFlow17, MvPolynomial.aeval_X]
      dsimp [jetCurveC, jetStateC, jetFrameAxis]
      have hd_lin : dotC ((((‖z t 0 - z t 3‖)⁻¹ : ℝ) : ℂ) * (z t 0 - z t 3)) (w t 0 - w t 3) =
          (‖z t 0 - z t 3‖)⁻¹ * dotC (z t 0 - z t 3) (w t 0 - w t 3) := by
        unfold dotC; simp; ring
      rw [hd_lin]; field_simp [hpos.ne']
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hdot_pos 1
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hwedge_pos 1
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hdot_pos 2
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hwedge_pos 2
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hdot_vel 0
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hwedge_vel 0
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hdot_vel 1
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hwedge_vel 1
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hdot_vel 2
    · simpa [jetFlow17, jetCurveC, jetStateC, ω_t] using hwedge_vel 2
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (0 : Fin 4) ≠ 1 by decide)
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (0 : Fin 4) ≠ 2 by decide)
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (0 : Fin 4) ≠ 3 by decide)
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (1 : Fin 4) ≠ 2 by decide)
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (1 : Fin 4) ≠ 3 by decide)
    · simpa [jetFlow17, jetCurveC, jetStateC] using hrecip_deriv (show (2 : Fin 4) ≠ 3 by decide)
  · intro t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq =>
      absurd (hSol.collisionFree t ht heq) (by decide)
    rw [jetCurveC, aeval_jetInertia17 (hcent t) hne03, hI t ht, sub_self, mul_zero]
  · intro t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq =>
      absurd (hSol.collisionFree t ht heq) (by decide)
    rw [jetCurveC, aeval_jetKineticSum6 (hw_cent t ht) hne03,
        aeval_jetPotential6 (z t) (w t), h2T_const t ht, hU_const t ht]
  · intro t ht
    have hne03 : z t 0 ≠ z t 3 := fun heq =>
      absurd (hSol.collisionFree t ht heq) (by decide)
    rw [jetCurveC, aeval_jetKineticSum6 (hw_cent t ht) hne03, h2T_const t ht]
    positivity

/-! ## 3. Multivariate Polynomial Chain Rule & Lie-Derivative Jet Tower -/

/-- Formal Lie derivative of `P : MvPolynomial (Fin m) ℝ` along `V : Fin m → MvPolynomial (Fin m) ℝ`. -/
noncomputable def polyLieDeriv {m : ℕ} (V : Fin m → MvPolynomial (Fin m) ℝ)
    (P : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ k : Fin m, MvPolynomial.pderiv k P * V k

lemma hasDerivAt_aeval_mvPoly {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    {γ : ℝ → Fin m → ℝ} {γ' : Fin m → ℝ} {t : ℝ}
    (hd : ∀ k : Fin m, HasDerivAt (fun s => γ s k) (γ' k) t) :
    HasDerivAt (fun s => MvPolynomial.aeval (γ s) P)
      (∑ k : Fin m, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k P) * γ' k) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun s => MvPolynomial.aeval (γ s) (MvPolynomial.C c)) = fun _ => c :=
      funext fun _ => by simp
    rw [hfn]
    have hdv : (∑ k : Fin m,
        MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.C c)) * γ' k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [MvPolynomial.pderiv_C, map_zero, zero_mul]
    rw [hdv]
    exact hasDerivAt_const t c
  | add p q ihp ihq =>
    have hsum := ihp.add ihq
    change HasDerivAt (fun s => MvPolynomial.aeval (γ s) p + MvPolynomial.aeval (γ s) q) _ t at hsum
    have hfn : (fun s => MvPolynomial.aeval (γ s) p + MvPolynomial.aeval (γ s) q) =
        fun s => MvPolynomial.aeval (γ s) (p + q) :=
      funext fun _ => (map_add _ p q).symm
    rw [hfn] at hsum
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p i ihp =>
    have hprod := ihp.mul (hd i)
    change HasDerivAt (fun s => MvPolynomial.aeval (γ s) p * γ s i) _ t at hprod
    have hfn : (fun s => MvPolynomial.aeval (γ s) p * γ s i) =
        fun s => MvPolynomial.aeval (γ s) (p * MvPolynomial.X i) :=
      funext fun _ => by simp
    rw [hfn] at hprod
    refine hprod.congr_deriv ?_
    simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k : Fin m,
        MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) *
          MvPolynomial.aeval (γ t) (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) * γ' k) =
        (∑ k : Fin m, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ' k) * γ t i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp; ring
    have h2 : (∑ k : Fin m,
        MvPolynomial.aeval (γ t) p *
          MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin m) ℝ)) * γ' k) =
        MvPolynomial.aeval (γ t) p * γ' i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hk0 : MvPolynomial.pderiv k (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) = 0 :=
          MvPolynomial.pderiv_X_of_ne (Ne.symm hki)
        rw [hk0, map_zero, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2]

/-- Iterated Lie derivatives of `jetInertia17` along `jetFlow17`. -/
noncomputable def jetInertiaDeriv : ℕ → MvPolynomial (Fin 17) ℝ
  | 0 => jetInertia17
  | n + 1 => polyLieDeriv jetFlow17 (jetInertiaDeriv n)

/-- **Vanishing of All Iterated Polynomial Inertia Lie Derivatives Along Trajectories (`0 sorry`):** -/
theorem aeval_jetInertiaDeriv_eq_zero
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    ∀ (n : ℕ) (t : ℝ), t ∈ Ioo a b →
      MvPolynomial.aeval (jetCurveC z w t) (jetInertiaDeriv n) = 0 := by
  obtain ⟨hd_γ, hI0, _, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  intro n
  induction n with
  | zero => exact hI0
  | succ n ihn =>
    intro t ht
    have hd_P := hasDerivAt_aeval_mvPoly (jetInertiaDeriv n) (hd_γ t ht)
    have hconst0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hev : (fun s => MvPolynomial.aeval (jetCurveC z w s) (jetInertiaDeriv n)) =ᶠ[nhds t]
        fun _ => 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, ihn⟩
    have hderiv0 := hd_P.unique (hconst0.congr_of_eventuallyEq hev)
    change MvPolynomial.aeval (jetCurveC z w t) (polyLieDeriv jetFlow17 (jetInertiaDeriv n)) = 0
    unfold polyLieDeriv
    rw [map_sum]
    simpa only [map_mul] using hderiv0

/-! ## 4. Splitting `ℝ[X₀..X₁₆] → A[v₀..v₅]` (`A = ℂ[s₀..s₁₀]`) & Velocity-Degree Parity -/

abbrev JetShapeRing : Type := MvPolynomial (Fin 11) ℂ

/-- Generator map sending `Fin 17` into `MvPolynomial (Fin 6) JetShapeRing`:
- `0..4` -> `C (X 0) .. C (X 4)` (5 frame position variables),
- `5..10` -> `X 0 .. X 5` (6 frame velocity variables `v₀..v₅`),
- `11..16` -> `C (X 5) .. C (X 10)` (6 reciprocal-distance variables). -/
noncomputable def splitJet17Var (k : Fin 17) : MvPolynomial (Fin 6) JetShapeRing :=
  if h1 : k.val < 5 then
    MvPolynomial.C (MvPolynomial.X ⟨k.val, by omega⟩)
  else if h2 : k.val < 11 then
    MvPolynomial.X ⟨k.val - 5, by omega⟩
  else
    MvPolynomial.C (MvPolynomial.X ⟨k.val - 6, by omega⟩)

/-- Canonical ring homomorphism `ℝ[X₀..X₁₆] →+* (ℂ[s₀..s₁₀])[v₀..v₅]`. -/
noncomputable def splitJet17Hom :
    MvPolynomial (Fin 17) ℝ →+* MvPolynomial (Fin 6) JetShapeRing :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : JetShapeRing →+* MvPolynomial (Fin 6) JetShapeRing).comp
      ((algebraMap ℂ JetShapeRing).comp Complex.ofRealHom))
    splitJet17Var

/-- Complex 11-component shape + reciprocal-distance vector at a configuration `z : Fin 4 → ℂ`. -/
noncomputable def jetShapeVecC (z : Fin 4 → ℂ) : Fin 11 → ℂ
  | 0 => (‖z 0 - z 3‖ : ℂ)
  | 1 => (dotC (jetFrameAxis z) (z 1 - z 3) : ℂ)
  | 2 => (wedgeC (jetFrameAxis z) (z 1 - z 3) : ℂ)
  | 3 => (dotC (jetFrameAxis z) (z 2 - z 3) : ℂ)
  | 4 => (wedgeC (jetFrameAxis z) (z 2 - z 3) : ℂ)
  | 5 => ((‖z 1 - z 0‖)⁻¹ : ℂ)
  | 6 => ((‖z 2 - z 0‖)⁻¹ : ℂ)
  | 7 => ((‖z 3 - z 0‖)⁻¹ : ℂ)
  | 8 => ((‖z 2 - z 1‖)⁻¹ : ℂ)
  | 9 => ((‖z 3 - z 1‖)⁻¹ : ℂ)
  | 10 => ((‖z 3 - z 2‖)⁻¹ : ℂ)

/-- Complex 6-component relative velocity vector at `(z, w)`. -/
noncomputable def jetVelVecC (z w : Fin 4 → ℂ) : Fin 6 → ℂ
  | 0 => (dotC (jetFrameAxis z) (w 0 - w 3) : ℂ)
  | 1 => (wedgeC (jetFrameAxis z) (w 0 - w 3) : ℂ)
  | 2 => (dotC (jetFrameAxis z) (w 1 - w 3) : ℂ)
  | 3 => (wedgeC (jetFrameAxis z) (w 1 - w 3) : ℂ)
  | 4 => (dotC (jetFrameAxis z) (w 2 - w 3) : ℂ)
  | 5 => (wedgeC (jetFrameAxis z) (w 2 - w 3) : ℂ)

/-- Compatibility of `splitJet17Hom` with real `aeval (jetStateC z w)`. -/
lemma aeval_splitJet17Hom (z w : Fin 4 → ℂ) (P : MvPolynomial (Fin 17) ℝ) :
    MvPolynomial.aeval (jetVelVecC z w)
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC z)).toRingHom (splitJet17Hom P)) =
      ((MvPolynomial.aeval (jetStateC z w) P : ℝ) : ℂ) := by
  let evS : JetShapeRing →+* ℂ := (MvPolynomial.aeval (jetShapeVecC z)).toRingHom
  let evV : MvPolynomial (Fin 6) ℂ →+* ℂ := (MvPolynomial.aeval (jetVelVecC z w)).toRingHom
  let lhsHom : MvPolynomial (Fin 17) ℝ →+* ℂ :=
    evV.comp ((MvPolynomial.map evS).comp splitJet17Hom)
  let rhsHom : MvPolynomial (Fin 17) ℝ →+* ℂ :=
    Complex.ofRealHom.comp (MvPolynomial.aeval (jetStateC z w)).toRingHom
  have heq : lhsHom = rhsHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      dsimp only [lhsHom, rhsHom, RingHom.comp_apply]
      unfold splitJet17Hom
      rw [MvPolynomial.eval₂Hom_C]
      simp [evV, evS]
    · intro k
      dsimp only [lhsHom, rhsHom, RingHom.comp_apply]
      unfold splitJet17Hom
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases k <;>
        (simp [splitJet17Var, evV, evS, jetShapeVecC, jetVelVecC, jetStateC])
  exact DFunLike.congr_fun heq P

/-- Velocity-exponent sum on `Fin 17 →₀ ℕ` (`k ∈ {5..10}`). -/
def velDeg17 (μ : Fin 17 →₀ ℕ) : ℕ :=
  μ 5 + μ 6 + μ 7 + μ 8 + μ 9 + μ 10

private lemma velDeg17_zero : velDeg17 0 = 0 := rfl

private lemma velDeg17_add (μ ν : Fin 17 →₀ ℕ) :
    velDeg17 (μ + ν) = velDeg17 μ + velDeg17 ν := by
  unfold velDeg17; simp only [Finsupp.add_apply]; omega

private lemma velDeg17_single (k : Fin 17) :
    velDeg17 (Finsupp.single k 1) = if 5 ≤ k.val ∧ k.val < 11 then 1 else 0 := by
  fin_cases k <;> simp [velDeg17]

/-- Exact velocity-degree parity predicate in `ℝ[X₀..X₁₆]`: every monomial has `velDeg17 ≤ n` and
`velDeg17 ≡ n (mod 2)`. -/
def HasVelParityBound (n : ℕ) (P : MvPolynomial (Fin 17) ℝ) : Prop :=
  ∀ μ ∈ P.support, velDeg17 μ ≤ n ∧ velDeg17 μ % 2 = n % 2

private lemma hasVelParityBound_zero : HasVelParityBound 0 (0 : MvPolynomial (Fin 17) ℝ) := by
  intro μ hμ; simp at hμ

private lemma hasVelParityBound_C (c : ℝ) :
    HasVelParityBound 0 (MvPolynomial.C c) := by
  intro μ hμ
  rw [MvPolynomial.mem_support_iff] at hμ
  by_cases h0 : μ = 0
  · subst h0; exact ⟨le_rfl, rfl⟩
  · simp [MvPolynomial.coeff_C, Ne.symm h0] at hμ

private lemma hasVelParityBound_X_nonvel {k : Fin 17} (hk : ¬(5 ≤ k.val ∧ k.val < 11)) :
    HasVelParityBound 0 (MvPolynomial.X k) := by
  intro μ hμ
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at hμ
  split_ifs at hμ with h1
  · norm_num at h1
  · rw [Finset.mem_singleton] at hμ
    subst hμ
    simp [velDeg17_single, hk]

private lemma hasVelParityBound_X_vel {k : Fin 17} (hk : 5 ≤ k.val ∧ k.val < 11) :
    HasVelParityBound 1 (MvPolynomial.X k) := by
  intro μ hμ
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at hμ
  split_ifs at hμ with h1
  · norm_num at h1
  · rw [Finset.mem_singleton] at hμ
    subst hμ
    simp [velDeg17_single, hk]

private lemma hasVelParityBound_lift {n m : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) (hle : n ≤ m) (hpar : n % 2 = m % 2) :
    HasVelParityBound m P := by
  intro μ hμ
  obtain ⟨h1, h2⟩ := hP μ hμ
  exact ⟨h1.trans hle, h2.trans hpar⟩

private lemma hasVelParityBound_add {n : ℕ} {P Q : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) (hQ : HasVelParityBound n Q) :
    HasVelParityBound n (P + Q) := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  · exact hP μ h
  · exact hQ μ h

private lemma hasVelParityBound_neg {n : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) : HasVelParityBound n (-P) := by
  intro μ hμ
  rw [MvPolynomial.support_neg] at hμ
  exact hP μ hμ

private lemma hasVelParityBound_sub {n : ℕ} {P Q : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) (hQ : HasVelParityBound n Q) :
    HasVelParityBound n (P - Q) := by
  rw [sub_eq_add_neg]; exact hasVelParityBound_add hP (hasVelParityBound_neg hQ)

private lemma hasVelParityBound_mul {n₁ n₂ : ℕ} {P Q : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n₁ P) (hQ : HasVelParityBound n₂ Q) :
    HasVelParityBound (n₁ + n₂) (P * Q) := by
  intro μ hμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  obtain ⟨h1, hp1⟩ := hP μ₁ hμ₁
  obtain ⟨h2, hp2⟩ := hQ μ₂ hμ₂
  rw [velDeg17_add]
  refine ⟨Nat.add_le_add h1 h2, ?_⟩
  omega

private lemma hasVelParityBound_pow {n : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) (e : ℕ) :
    HasVelParityBound (e * n) (P ^ e) := by
  induction e with
  | zero =>
    rw [zero_mul, pow_zero]
    exact hasVelParityBound_C 1
  | succ e ihe =>
    rw [pow_succ, Nat.succ_mul]
    exact hasVelParityBound_mul ihe hP

private lemma hasVelParityBound_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → MvPolynomial (Fin 17) ℝ) (hf : ∀ i ∈ s, HasVelParityBound n (f i)) :
    HasVelParityBound n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ hμ; simp at hμ
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact hasVelParityBound_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasVelParityBound_jetPos1 (i : Fin 4) : HasVelParityBound 0 (jetPos1 i) := by
  fin_cases i
  · exact hasVelParityBound_X_nonvel (by decide)
  · exact hasVelParityBound_X_nonvel (by decide)
  · exact hasVelParityBound_X_nonvel (by decide)
  · exact hasVelParityBound_zero

private lemma hasVelParityBound_jetPos2 (i : Fin 4) : HasVelParityBound 0 (jetPos2 i) := by
  fin_cases i
  · exact hasVelParityBound_zero
  · exact hasVelParityBound_X_nonvel (by decide)
  · exact hasVelParityBound_X_nonvel (by decide)
  · exact hasVelParityBound_zero

private lemma hasVelParityBound_jetVel1 (i : Fin 4) : HasVelParityBound 1 (jetVel1 i) := by
  fin_cases i
  · exact hasVelParityBound_X_vel (by decide)
  · exact hasVelParityBound_X_vel (by decide)
  · exact hasVelParityBound_X_vel (by decide)
  · intro μ hμ; simp [jetVel1] at hμ

private lemma hasVelParityBound_jetVel2 (i : Fin 4) : HasVelParityBound 1 (jetVel2 i) := by
  fin_cases i
  · exact hasVelParityBound_X_vel (by decide)
  · exact hasVelParityBound_X_vel (by decide)
  · exact hasVelParityBound_X_vel (by decide)
  · intro μ hμ; simp [jetVel2] at hμ

private lemma hasVelParityBound_jetRecip (i j : Fin 4) : HasVelParityBound 0 (jetRecip i j) := by
  fin_cases i <;> fin_cases j <;> exact hasVelParityBound_X_nonvel (by decide)

private lemma hasVelParityBound_jetOmega : HasVelParityBound 1 jetOmega := by
  unfold jetOmega
  simpa using hasVelParityBound_mul
    (hasVelParityBound_X_nonvel (k := 13) (by decide))
    (hasVelParityBound_X_vel (k := 6) (by decide))

private lemma hasVelParityBound_jetAccel1 (i : Fin 4) : HasVelParityBound 0 (jetAccel1 i) := by
  unfold jetAccel1
  refine hasVelParityBound_sum _ _ fun j _ => ?_
  simpa using hasVelParityBound_mul
    (hasVelParityBound_pow (hasVelParityBound_jetRecip i j) 3)
    (hasVelParityBound_sub (hasVelParityBound_jetPos1 j) (hasVelParityBound_jetPos1 i))

private lemma hasVelParityBound_jetAccel2 (i : Fin 4) : HasVelParityBound 0 (jetAccel2 i) := by
  unfold jetAccel2
  refine hasVelParityBound_sum _ _ fun j _ => ?_
  simpa using hasVelParityBound_mul
    (hasVelParityBound_pow (hasVelParityBound_jetRecip i j) 3)
    (hasVelParityBound_sub (hasVelParityBound_jetPos2 j) (hasVelParityBound_jetPos2 i))

private lemma hasVelParityBound_jetRecipDeriv (i j : Fin 4) :
    HasVelParityBound 1 (jetRecipDeriv i j) := by
  unfold jetRecipDeriv
  apply hasVelParityBound_neg
  have h1 : HasVelParityBound 1 ((jetPos1 j - jetPos1 i) * (jetVel1 j - jetVel1 i)) := by
    simpa using hasVelParityBound_mul
      (hasVelParityBound_sub (hasVelParityBound_jetPos1 j) (hasVelParityBound_jetPos1 i))
      (hasVelParityBound_sub (hasVelParityBound_jetVel1 j) (hasVelParityBound_jetVel1 i))
  have h2 : HasVelParityBound 1 ((jetPos2 j - jetPos2 i) * (jetVel2 j - jetVel2 i)) := by
    simpa using hasVelParityBound_mul
      (hasVelParityBound_sub (hasVelParityBound_jetPos2 j) (hasVelParityBound_jetPos2 i))
      (hasVelParityBound_sub (hasVelParityBound_jetVel2 j) (hasVelParityBound_jetVel2 i))
  simpa using hasVelParityBound_mul
    (hasVelParityBound_pow (hasVelParityBound_jetRecip i j) 3)
    (hasVelParityBound_add h1 h2)

private lemma hasVelParityBound_jetFlow_nonvel {k : Fin 17} (hk : ¬(5 ≤ k.val ∧ k.val < 11)) :
    HasVelParityBound 1 (jetFlow17 k) := by
  have hωX : ∀ {j : Fin 17}, ¬(5 ≤ j.val ∧ j.val < 11) →
      HasVelParityBound 1 (jetOmega * MvPolynomial.X j) := fun hj => by
    simpa using hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_nonvel hj)
  fin_cases k <;> simp at hk <;> dsimp [jetFlow17]
  · exact hasVelParityBound_X_vel (by decide)
  · exact hasVelParityBound_add (hasVelParityBound_X_vel (by decide)) (hωX (by decide))
  · exact hasVelParityBound_sub (hasVelParityBound_X_vel (by decide)) (hωX (by decide))
  · exact hasVelParityBound_add (hasVelParityBound_X_vel (by decide)) (hωX (by decide))
  · exact hasVelParityBound_sub (hasVelParityBound_X_vel (by decide)) (hωX (by decide))
  · exact hasVelParityBound_jetRecipDeriv 0 1
  · exact hasVelParityBound_jetRecipDeriv 0 2
  · exact hasVelParityBound_jetRecipDeriv 0 3
  · exact hasVelParityBound_jetRecipDeriv 1 2
  · exact hasVelParityBound_jetRecipDeriv 1 3
  · exact hasVelParityBound_jetRecipDeriv 2 3

private lemma hasVelParityBound_jetFlow_vel {k : Fin 17} (hk : 5 ≤ k.val ∧ k.val < 11) :
    HasVelParityBound 2 (jetFlow17 k) := by
  have h0_to_2 : ∀ {Q}, HasVelParityBound 0 Q → HasVelParityBound 2 Q := fun hQ =>
    hasVelParityBound_lift hQ (by omega) rfl
  fin_cases k <;> simp at hk <;> dsimp [jetFlow17]
  · exact hasVelParityBound_add
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel1 0) (hasVelParityBound_jetAccel1 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))
  · exact hasVelParityBound_sub
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel2 0) (hasVelParityBound_jetAccel2 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))
  · exact hasVelParityBound_add
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel1 1) (hasVelParityBound_jetAccel1 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))
  · exact hasVelParityBound_sub
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel2 1) (hasVelParityBound_jetAccel2 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))
  · exact hasVelParityBound_add
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel1 2) (hasVelParityBound_jetAccel1 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))
  · exact hasVelParityBound_sub
      (h0_to_2 (hasVelParityBound_sub (hasVelParityBound_jetAccel2 2) (hasVelParityBound_jetAccel2 3)))
      (hasVelParityBound_mul hasVelParityBound_jetOmega (hasVelParityBound_X_vel (by decide)))

lemma hasVelParityBound_polyLieDeriv {n : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) :
    HasVelParityBound (n + 1) (polyLieDeriv jetFlow17 P) := by
  unfold polyLieDeriv
  refine hasVelParityBound_sum _ _ fun k _ => ?_
  by_cases hk : 5 ≤ k.val ∧ k.val < 11
  · rcases n with _ | m
    · intro μ hμ
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨ν, hν, _, _, _⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hν
      have hc_ne : P.coeff (ν + Finsupp.single k 1) ≠ 0 :=
        fun hc0 => hν (by rw [hc0, zero_mul])
      obtain ⟨hle0, _⟩ := hP (ν + Finsupp.single k 1) (MvPolynomial.mem_support_iff.mpr hc_ne)
      simp only [velDeg17_add, velDeg17_single, hk, and_self, ↓reduceIte] at hle0
      omega
    · have hp : HasVelParityBound m (MvPolynomial.pderiv k P) := by
        intro ν hν
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hν
        have hc_ne : P.coeff (ν + Finsupp.single k 1) ≠ 0 :=
          fun hc0 => hν (by rw [hc0, zero_mul])
        obtain ⟨hle, hpar⟩ :=
          hP (ν + Finsupp.single k 1) (MvPolynomial.mem_support_iff.mpr hc_ne)
        simp only [velDeg17_add, velDeg17_single, hk, and_self, ↓reduceIte] at hle hpar
        exact ⟨by omega, by omega⟩
      simpa [Nat.add_assoc] using hasVelParityBound_mul hp (hasVelParityBound_jetFlow_vel hk)
  · have hp : HasVelParityBound n (MvPolynomial.pderiv k P) := by
      intro ν hν
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hν
      have hc_ne : P.coeff (ν + Finsupp.single k 1) ≠ 0 :=
        fun hc0 => hν (by rw [hc0, zero_mul])
      obtain ⟨hle, hpar⟩ :=
        hP (ν + Finsupp.single k 1) (MvPolynomial.mem_support_iff.mpr hc_ne)
      simp only [velDeg17_add, velDeg17_single, hk, ↓reduceIte, add_zero] at hle hpar
      exact ⟨hle, hpar⟩
    exact hasVelParityBound_mul hp (hasVelParityBound_jetFlow_nonvel hk)

theorem hasVelParityBound_jetInertiaDeriv (n : ℕ) :
    HasVelParityBound n (jetInertiaDeriv n) := by
  induction n with
  | zero =>
    unfold jetInertiaDeriv jetInertia17
    refine hasVelParityBound_sub (hasVelParityBound_sum _ _ fun e _ => ?_) (hasVelParityBound_C 4)
    have h1 := hasVelParityBound_pow
      (hasVelParityBound_sub (hasVelParityBound_jetPos1 (sqDistPair e).2)
        (hasVelParityBound_jetPos1 (sqDistPair e).1)) 2
    have h2 := hasVelParityBound_pow
      (hasVelParityBound_sub (hasVelParityBound_jetPos2 (sqDistPair e).2)
        (hasVelParityBound_jetPos2 (sqDistPair e).1)) 2
    simpa using hasVelParityBound_add h1 h2
  | succ n ihn =>
    exact hasVelParityBound_polyLieDeriv ihn

/-! ## 5. Velocity Degree in `A[v₀..v₅]` & Kinetic-Potential Degree-`n` Homogenization -/

private lemma support_splitJet17Hom_monomial_deg {μ : Fin 17 →₀ ℕ} {c : ℝ}
    {α : Fin 6 →₀ ℕ} (hα : α ∈ (splitJet17Hom (MvPolynomial.monomial μ c)).support) :
    α.degree = velDeg17 μ := by
  have hhom : (splitJet17Hom (MvPolynomial.monomial μ c)).IsHomogeneous (velDeg17 μ) := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : (splitJet17Hom (MvPolynomial.C c)).IsHomogeneous 0 := by
      unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_C]
      exact MvPolynomial.isHomogeneous_C _ _
    have hfactor_deg : ∀ k : Fin 17,
        (splitJet17Hom (MvPolynomial.X k ^ μ k)).IsHomogeneous
          (μ k * (if 5 ≤ k.val ∧ k.val < 11 then 1 else 0)) := by
      intro k
      rw [map_pow]
      unfold splitJet17Hom
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases k
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (0 : Fin 6) (μ 5)
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (1 : Fin 6) (μ 6)
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (2 : Fin 6) (μ 7)
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (3 : Fin 6) (μ 8)
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (4 : Fin 6) (μ 9)
      · dsimp [splitJet17Var]; simpa using MvPolynomial.isHomogeneous_X_pow (R := JetShapeRing) (5 : Fin 6) (μ 10)
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
      · dsimp [splitJet17Var]; rw [← MvPolynomial.C_pow]; exact MvPolynomial.isHomogeneous_C _ _
    have hprod_hom : (∏ k ∈ μ.support, splitJet17Hom (MvPolynomial.X k ^ μ k)).IsHomogeneous
        (∑ k ∈ μ.support, μ k * (if 5 ≤ k.val ∧ k.val < 11 then 1 else 0)) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ => hfactor_deg k
    have hsum_eq : (∑ k ∈ μ.support, μ k * (if 5 ≤ k.val ∧ k.val < 11 then 1 else 0)) =
        velDeg17 μ := by
      have huniv : (∑ k ∈ μ.support, μ k * (if 5 ≤ k.val ∧ k.val < 11 then 1 else 0)) =
          ∑ k : Fin 17, μ k * (if 5 ≤ k.val ∧ k.val < 11 then 1 else 0) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
      rw [huniv]
      unfold velDeg17
      simp [Fin.sum_univ_succ]
      omega
    rw [Finsupp.prod, map_prod]
    have hmul := hC.mul hprod_hom
    rwa [zero_add, hsum_eq] at hmul
  have hd := hhom (MvPolynomial.mem_support_iff.mp hα)
  rw [Finsupp.degree_eq_weight_one]
  exact hd

lemma splitJet17Hom_support_parity {n : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) :
    ∀ α ∈ (splitJet17Hom P).support, α.degree ≤ n ∧ α.degree % 2 = n % 2 := by
  intro α hα
  have hsum : splitJet17Hom P = ∑ μ ∈ P.support, splitJet17Hom (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum] at hα
  have hex : ∃ μ ∈ P.support, (splitJet17Hom (MvPolynomial.monomial μ (P.coeff μ))).coeff α ≠ 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hα
    by_contra hall
    apply hα
    refine Finset.sum_eq_zero fun μ hμ => ?_
    exact Classical.not_not.mp fun hne => hall ⟨μ, hμ, hne⟩
  rcases hex with ⟨μ, hμ, hne⟩
  have hdeg := support_splitJet17Hom_monomial_deg (MvPolynomial.mem_support_iff.mpr hne)
  rw [hdeg]
  exact hP μ hμ

lemma splitJet17Hom_sum_homogeneousComponents {n : ℕ} {P : MvPolynomial (Fin 17) ℝ}
    (hP : HasVelParityBound n P) :
    splitJet17Hom P =
      ∑ m ∈ Finset.range (n / 2 + 1),
        MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom P) := by
  ext α
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ (splitJet17Hom P).support
  · obtain ⟨hle, hpar⟩ := splitJet17Hom_support_parity hP α hα
    let m0 : ℕ := (n - α.degree) / 2
    have hm0_mem : m0 ∈ Finset.range (n / 2 + 1) := by
      rw [Finset.mem_range]; dsimp [m0]; omega
    have hdeg_m0 : α.degree = n - 2 * m0 := by dsimp [m0]; omega
    rw [Finset.sum_eq_single m0]
    · simp [MvPolynomial.coeff_homogeneousComponent, hdeg_m0]
    · intro m hm hm_ne
      rw [Finset.mem_range] at hm
      have hdeg_ne : α.degree ≠ n - 2 * m := by dsimp [m0] at hm_ne; omega
      simp [MvPolynomial.coeff_homogeneousComponent, hdeg_ne]
    · intro hnot; exact absurd hm0_mem hnot
  · have hc0 : (splitJet17Hom P).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
    simp [MvPolynomial.coeff_homogeneousComponent, hc0]

/-- Quadratic homogeneous velocity form `Q(v) ∈ A[v₀..v₅]` (`splitJet17Hom jetKineticSum6`). -/
noncomputable def splitKineticQuad : MvPolynomial (Fin 6) JetShapeRing :=
  splitJet17Hom jetKineticSum6

/-- Shape potential sum `U_A = X 5 + X 6 + X 7 + X 8 + X 9 + X 10 ∈ A = ℂ[s₀..s₁₀]`. -/
noncomputable def shapePotential11 : JetShapeRing :=
  MvPolynomial.X 5 + MvPolynomial.X 6 + MvPolynomial.X 7 +
    MvPolynomial.X 8 + MvPolynomial.X 9 + MvPolynomial.X 10

lemma splitKineticQuad_isHomogeneous : splitKineticQuad.IsHomogeneous 2 := by
  have hv1 : ∀ i : Fin 4, (splitJet17Hom (jetVel1 i)).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · dsimp [jetVel1]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (0 : Fin 6)
    · dsimp [jetVel1]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (2 : Fin 6)
    · dsimp [jetVel1]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (4 : Fin 6)
    · dsimp [jetVel1]; rw [map_zero]; exact MvPolynomial.isHomogeneous_zero _ _ 1
  have hv2 : ∀ i : Fin 4, (splitJet17Hom (jetVel2 i)).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · dsimp [jetVel2]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (1 : Fin 6)
    · dsimp [jetVel2]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (3 : Fin 6)
    · dsimp [jetVel2]; unfold splitJet17Hom; rw [MvPolynomial.eval₂Hom_X']
      dsimp [splitJet17Var]; exact MvPolynomial.isHomogeneous_X JetShapeRing (5 : Fin 6)
    · dsimp [jetVel2]; rw [map_zero]; exact MvPolynomial.isHomogeneous_zero _ _ 1
  unfold splitKineticQuad jetKineticSum6
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ 2 fun e _ => ?_
  simp only [map_add, map_pow, map_sub]
  have h1 : ((splitJet17Hom (jetVel1 (sqDistPair e).2) -
      splitJet17Hom (jetVel1 (sqDistPair e).1)) ^ 2).IsHomogeneous 2 := by
    simpa using ((hv1 (sqDistPair e).2).sub (hv1 (sqDistPair e).1)).pow 2
  have h2 : ((splitJet17Hom (jetVel2 (sqDistPair e).2) -
      splitJet17Hom (jetVel2 (sqDistPair e).1)) ^ 2).IsHomogeneous 2 := by
    simpa using ((hv2 (sqDistPair e).2).sub (hv2 (sqDistPair e).1)).pow 2
  exact h1.add h2

private lemma aeval_smul_of_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : P.IsHomogeneous d) (lam : ℂ) (v : Fin 6 → ℂ) :
    MvPolynomial.aeval (fun i => lam * v i) P = lam ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hdeg : (∑ i : Fin 6, x i) = d := by
    have h := hP (MvPolynomial.mem_support_iff.mp hx)
    rw [Finsupp.weight_apply] at h
    simpa [Finsupp.sum_fintype] using h
  have hprod : (∏ i : Fin 6, (lam * v i) ^ x i) = lam ^ d * ∏ i : Fin 6, v i ^ x i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

/-- **Degree-`n` Homogeneous Velocity-Jet Polynomial (`0 sorry`):**
Homogenizes `splitJet17Hom (jetInertiaDeriv n)` to homogeneous velocity degree `n` using the
virial relation `splitKineticQuad = 4 * shapePotential11`. -/
noncomputable def homogJetPoly (n : ℕ) : MvPolynomial (Fin 6) JetShapeRing :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)) *
      (splitKineticQuad ^ m) *
      MvPolynomial.C ((4 * shapePotential11) ^ (n / 2 - m))

theorem homogJetPoly_isHomogeneous (n : ℕ) : (homogJetPoly n).IsHomogeneous n := by
  unfold homogJetPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  have h1 : (MvPolynomial.homogeneousComponent (n - 2 * m)
      (splitJet17Hom (jetInertiaDeriv n))).IsHomogeneous (n - 2 * m) :=
    MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have h2 : (splitKineticQuad ^ m).IsHomogeneous (1 * (2 * m)) := by
    rw [one_mul]
    simpa [mul_comm] using splitKineticQuad_isHomogeneous.pow m
  rw [one_mul] at h2
  have h3 : (MvPolynomial.C ((4 * shapePotential11) ^ (n / 2 - m)) :
      MvPolynomial (Fin 6) JetShapeRing).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h123 := (h1.mul h2).mul h3
  have hdeg : (n - 2 * m) + 2 * m + 0 = n := by omega
  rwa [hdeg] at h123

lemma aeval_shapePotential11 (z : Fin 4 → ℂ) :
    MvPolynomial.aeval (jetShapeVecC z) shapePotential11 = ((potentialEnergyC 1 m4 z : ℝ) : ℂ) := by
  unfold shapePotential11
  rw [unit4_potential_eq_sum_inv, Fin.sum_univ_six]
  simp only [map_add, MvPolynomial.aeval_X]
  dsimp [jetShapeVecC, distEdge, sqDistPair, Matrix.cons_val]
  push_cast; ring

/-- **Trajectory Vanishing of All Homogenized Velocity-Jet Polynomials (`0 sorry`):** -/
theorem aeval_homogJetPoly_on_trajectory
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    jetVelVecC (z t) (w t) ≠ 0 ∧
    ∀ n : ℕ, MvPolynomial.aeval (jetVelVecC (z t) (w t))
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom (homogJetPoly n)) = 0 := by
  obtain ⟨_, _, hvir, hposK⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  have hQ_val : MvPolynomial.aeval (jetVelVecC (z t) (w t))
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom splitKineticQuad) =
      4 * MvPolynomial.aeval (jetShapeVecC (z t)) shapePotential11 := by
    unfold splitKineticQuad
    rw [aeval_splitJet17Hom,
        show jetStateC (z t) (w t) = jetCurveC z w t from rfl,
        hvir t ht, jetCurveC, aeval_jetPotential6, aeval_shapePotential11]
    push_cast; ring
  have hvel_ne : jetVelVecC (z t) (w t) ≠ 0 := by
    intro hv0
    have hQ0 : MvPolynomial.aeval (jetVelVecC (z t) (w t))
        (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom splitKineticQuad) = 0 := by
      have h0fn : jetVelVecC (z t) (w t) = fun i => (0 : ℂ) * (0 : Fin 6 → ℂ) i := by
        rw [hv0]; funext _; simp
      rw [h0fn, aeval_smul_of_isHomogeneous (splitKineticQuad_isHomogeneous.map _)]
      norm_num
    unfold splitKineticQuad at hQ0
    rw [aeval_splitJet17Hom] at hQ0
    have hreal0 : MvPolynomial.aeval (jetCurveC z w t) jetKineticSum6 = 0 :=
      Complex.ofReal_eq_zero.mp hQ0
    linarith [hposK t ht]
  refine ⟨hvel_ne, fun n => ?_⟩
  let ev_t : JetShapeRing →ₐ[ℂ] ℂ := MvPolynomial.aeval (jetShapeVecC (z t))
  change MvPolynomial.aeval (jetVelVecC (z t) (w t))
    (MvPolynomial.map ev_t.toRingHom (homogJetPoly n)) = 0
  unfold homogJetPoly
  rw [map_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (n / 2 + 1),
      MvPolynomial.aeval (jetVelVecC (z t) (w t))
        (MvPolynomial.map ev_t.toRingHom
          (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)) *
            splitKineticQuad ^ m *
            MvPolynomial.C ((4 * shapePotential11) ^ (n / 2 - m)))) =
      (4 * ev_t shapePotential11) ^ (n / 2) *
        MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.aeval_C, map_ofNat]
    change MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) *
        MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom splitKineticQuad) ^ m *
        (4 * ev_t shapePotential11) ^ (n / 2 - m) = _
    rw [hQ_val]
    have hpow : (4 * ev_t shapePotential11) ^ m *
        (4 * ev_t shapePotential11) ^ (n / 2 - m) =
        (4 * ev_t shapePotential11) ^ (n / 2) := by
      rw [← pow_add]
      congr 1; omega
    calc _ = MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) *
          ((4 * ev_t shapePotential11) ^ m *
            (4 * ev_t shapePotential11) ^ (n / 2 - m)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum,
      ← splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetInertiaDeriv n)]
  dsimp only [ev_t]
  rw [aeval_splitJet17Hom,
      show jetStateC (z t) (w t) = jetCurveC z w t from rfl,
      aeval_jetInertiaDeriv_eq_zero hSol hcent hI n t ht,
      Complex.ofReal_zero, mul_zero]

/-- **Projective-to-Affine / Zero-Kinetic Dichotomy at Any Specialization (`0 sorry`):**
At any specialization `ev : JetShapeRing →ₐ[ℂ] ℂ` with `ev shapePotential11 ≠ 0`, any nonzero
common root `v ∈ ℂ⁶ \ {0}` of `homogJetPoly n` (`n ∈ S`) EITHER:
- satisfies `(ev splitKineticQuad)(v) = 0` (`B = 0`) and annihilates the top homogeneous component
  `homogeneousComponent n (splitJet17Hom (jetInertiaDeriv n))` for every `n ∈ S`, OR
- rescales to `v' ∈ ℂ⁶ \ {0}` satisfying `(ev splitKineticQuad)(v') = 4 * ev shapePotential11` and
  annihilating the unhomogenized Lie-derivative polynomials `splitJet17Hom (jetInertiaDeriv n)` for
  every `n ∈ S`. -/
theorem homogJetPoly_zero_dichotomy
    (ev : JetShapeRing →ₐ[ℂ] ℂ)
    (hU_ne : ev shapePotential11 ≠ 0)
    {v : Fin 6 → ℂ} (hv_ne : v ≠ 0)
    {S : Set ℕ}
    (hzero : ∀ n ∈ S,
      MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom (homogJetPoly n)) = 0) :
    (MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) = 0 ∧
      ∀ n ∈ S, MvPolynomial.aeval v
        (MvPolynomial.map ev.toRingHom
          (MvPolynomial.homogeneousComponent n (splitJet17Hom (jetInertiaDeriv n)))) = 0) ∨
    (∃ v' : Fin 6 → ℂ, v' ≠ 0 ∧
      MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) =
        4 * ev shapePotential11 ∧
      ∀ n ∈ S, MvPolynomial.aeval v'
        (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetInertiaDeriv n))) = 0) := by
  have h4U_ne : (4 : ℂ) * ev shapePotential11 ≠ 0 := mul_ne_zero (by norm_num) hU_ne
  by_cases hQ0 : MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) = 0
  · left
    refine ⟨hQ0, fun n hn => ?_⟩
    have hz := hzero n hn
    unfold homogJetPoly at hz
    rw [map_sum, map_sum] at hz
    rw [Finset.sum_eq_single 0] at hz
    · simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, map_mul,
        MvPolynomial.map_C, MvPolynomial.aeval_C, map_pow, map_ofNat] at hz
      change MvPolynomial.aeval v
          (MvPolynomial.map ev.toRingHom
            (MvPolynomial.homogeneousComponent n (splitJet17Hom (jetInertiaDeriv n)))) *
        (4 * ev shapePotential11) ^ (n / 2) = 0 at hz
      exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero (n / 2) h4U_ne)
    · intro m _ hm0
      simp only [map_mul, map_pow, hQ0, zero_pow hm0, mul_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  · right
    let c_target : ℂ := (4 * ev shapePotential11) /
      MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad)
    have hc_ne : c_target ≠ 0 := div_ne_zero h4U_ne hQ0
    obtain ⟨lam, hlam_sq⟩ := IsAlgClosed.isSquare c_target
    have hlam_ne : lam ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hlam_sq; exact hc_ne hlam_sq
    let v' : Fin 6 → ℂ := fun i => lam * v i
    have hv'_ne : v' ≠ 0 := by
      intro hv'0
      apply hv_ne
      funext i
      exact (mul_eq_zero.mp (congrFun hv'0 i)).resolve_left hlam_ne
    have hQ_v' : MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) =
        4 * ev shapePotential11 := by
      rw [aeval_smul_of_isHomogeneous (splitKineticQuad_isHomogeneous.map _) lam v]
      calc lam ^ 2 * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad)
          = (lam * lam) * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) := by ring
        _ = c_target * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) := by
            rw [← hlam_sq]
        _ = 4 * ev shapePotential11 := div_mul_cancel₀ _ hQ0
    refine ⟨v', hv'_ne, hQ_v', fun n hn => ?_⟩
    have hz_v' : MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom (homogJetPoly n)) = 0 := by
      rw [aeval_smul_of_isHomogeneous ((homogJetPoly_isHomogeneous n).map _) lam v,
          hzero n hn, mul_zero]
    unfold homogJetPoly at hz_v'
    rw [map_sum, map_sum] at hz_v'
    have hterm : ∀ m ∈ Finset.range (n / 2 + 1),
        MvPolynomial.aeval v'
          (MvPolynomial.map ev.toRingHom
            (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)) *
              splitKineticQuad ^ m *
              MvPolynomial.C ((4 * shapePotential11) ^ (n / 2 - m)))) =
        (4 * ev shapePotential11) ^ (n / 2) *
          MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) := by
      intro m hm
      rw [Finset.mem_range] at hm
      simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.aeval_C, map_ofNat]
      change MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) *
          MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) ^ m *
          (4 * ev shapePotential11) ^ (n / 2 - m) = _
      rw [hQ_v']
      have hpow : (4 * ev shapePotential11) ^ m * (4 * ev shapePotential11) ^ (n / 2 - m) =
          (4 * ev shapePotential11) ^ (n / 2) := by
        rw [← pow_add]; congr 1; omega
      calc _ = MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (n - 2 * m) (splitJet17Hom (jetInertiaDeriv n)))) *
            ((4 * ev shapePotential11) ^ m * (4 * ev shapePotential11) ^ (n / 2 - m)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum,
        ← splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetInertiaDeriv n)] at hz_v'
    exact (mul_eq_zero.mp hz_v').resolve_left (pow_ne_zero (n / 2) h4U_ne)

/-! ## 6. True-Degree Potential Lie-Derivative Tower `jetPotDeriv k` (`deg = k`) & Truncated Power-Series Evaluator -/

/-- Iterated Lie derivatives of `jetPotential6` along `jetFlow17` (`jetPotDeriv k` corresponds to
`U^{(k)} = (1/2) I^{(k+2)}`, with true top velocity degree `k = (k + 2) - 2`). -/
noncomputable def jetPotDeriv : ℕ → MvPolynomial (Fin 17) ℝ
  | 0 => jetPotential6
  | k + 1 => polyLieDeriv jetFlow17 (jetPotDeriv k)

theorem hasVelParityBound_jetPotDeriv (k : ℕ) :
    HasVelParityBound k (jetPotDeriv k) := by
  induction k with
  | zero =>
    unfold jetPotDeriv jetPotential6
    exact hasVelParityBound_add
      (hasVelParityBound_add
        (hasVelParityBound_add
          (hasVelParityBound_add
            (hasVelParityBound_add
              (hasVelParityBound_X_nonvel (by decide))
              (hasVelParityBound_X_nonvel (by decide)))
            (hasVelParityBound_X_nonvel (by decide)))
          (hasVelParityBound_X_nonvel (by decide)))
        (hasVelParityBound_X_nonvel (by decide)))
      (hasVelParityBound_X_nonvel (by decide))
  | succ k ihk =>
    exact hasVelParityBound_polyLieDeriv ihk

/-- **Vanishing of All Iterated Potential Lie Derivatives (`k ≥ 1`) Along Constant-Inertia Trajectories (`0 sorry`):** -/
theorem aeval_jetPotDeriv_eq_zero
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ t ∈ Ioo a b,
      MvPolynomial.aeval (jetCurveC z w t) (jetPotDeriv k) = 0 := by
  obtain ⟨hd_γ, _, _, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  obtain ⟨_, U0, _, hU_const, _⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol hcent hI
  have h1 : ∀ t ∈ Ioo a b, MvPolynomial.aeval (jetCurveC z w t) (jetPotDeriv 1) = 0 := by
    intro t ht
    have hd_P := hasDerivAt_aeval_mvPoly jetPotential6 (hd_γ t ht)
    have hconstU : HasDerivAt (fun _ : ℝ => U0) 0 t := hasDerivAt_const t U0
    have hev : (fun s => MvPolynomial.aeval (jetCurveC z w s) jetPotential6) =ᶠ[nhds t]
        fun _ => U0 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, ?_⟩
      intro s hs
      dsimp only [jetCurveC]
      rw [aeval_jetPotential6 (z s) (w s), hU_const s hs]
    have hderiv0 := hd_P.unique (hconstU.congr_of_eventuallyEq hev)
    change MvPolynomial.aeval (jetCurveC z w t) (polyLieDeriv jetFlow17 jetPotential6) = 0
    unfold polyLieDeriv
    rw [map_sum]
    simpa only [map_mul] using hderiv0
  intro k hk
  induction k with
  | zero => omega
  | succ m ihm =>
    rcases m with _ | r
    · exact h1
    · intro t ht
      have hprev : ∀ s ∈ Ioo a b,
          MvPolynomial.aeval (jetCurveC z w s) (jetPotDeriv (r + 1)) = 0 :=
        ihm (by omega)
      have hd_P := hasDerivAt_aeval_mvPoly (jetPotDeriv (r + 1)) (hd_γ t ht)
      have hconst0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hev : (fun s => MvPolynomial.aeval (jetCurveC z w s) (jetPotDeriv (r + 1))) =ᶠ[nhds t]
          fun _ => 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, hprev⟩
      have hderiv0 := hd_P.unique (hconst0.congr_of_eventuallyEq hev)
      change MvPolynomial.aeval (jetCurveC z w t)
        (polyLieDeriv jetFlow17 (jetPotDeriv (r + 1))) = 0
      unfold polyLieDeriv
      rw [map_sum]
      simpa only [map_mul] using hderiv0

/-- **Degree-`k` Homogeneous Potential-Jet Polynomial (`0 sorry`):**
Homogenizes `splitJet17Hom (jetPotDeriv k)` to its true top velocity degree `k`. -/
noncomputable def homogPotPoly (k : ℕ) : MvPolynomial (Fin 6) JetShapeRing :=
  ∑ m ∈ Finset.range (k / 2 + 1),
    MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)) *
      (splitKineticQuad ^ m) *
      MvPolynomial.C ((4 * shapePotential11) ^ (k / 2 - m))

theorem homogPotPoly_isHomogeneous (k : ℕ) : (homogPotPoly k).IsHomogeneous k := by
  unfold homogPotPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  have h1 : (MvPolynomial.homogeneousComponent (k - 2 * m)
      (splitJet17Hom (jetPotDeriv k))).IsHomogeneous (k - 2 * m) :=
    MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have h2 : (splitKineticQuad ^ m).IsHomogeneous (1 * (2 * m)) := by
    rw [one_mul]
    simpa [mul_comm] using splitKineticQuad_isHomogeneous.pow m
  rw [one_mul] at h2
  have h3 : (MvPolynomial.C ((4 * shapePotential11) ^ (k / 2 - m)) :
      MvPolynomial (Fin 6) JetShapeRing).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h123 := (h1.mul h2).mul h3
  have hdeg : (k - 2 * m) + 2 * m + 0 = k := by omega
  rwa [hdeg] at h123

theorem aeval_homogPotPoly_on_trajectory
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    {t : ℝ} (ht : t ∈ Ioo a b) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.aeval (jetVelVecC (z t) (w t))
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom (homogPotPoly k)) = 0 := by
  obtain ⟨_, _, hvir, _⟩ := unit_inertia_lifts_to_jetFlow17 hSol hcent hI
  have hQ_val : MvPolynomial.aeval (jetVelVecC (z t) (w t))
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom splitKineticQuad) =
      4 * MvPolynomial.aeval (jetShapeVecC (z t)) shapePotential11 := by
    unfold splitKineticQuad
    rw [aeval_splitJet17Hom,
        show jetStateC (z t) (w t) = jetCurveC z w t from rfl,
        hvir t ht, jetCurveC, aeval_jetPotential6, aeval_shapePotential11]
    push_cast; ring
  let ev_t : JetShapeRing →ₐ[ℂ] ℂ := MvPolynomial.aeval (jetShapeVecC (z t))
  change MvPolynomial.aeval (jetVelVecC (z t) (w t))
    (MvPolynomial.map ev_t.toRingHom (homogPotPoly k)) = 0
  unfold homogPotPoly
  rw [map_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (k / 2 + 1),
      MvPolynomial.aeval (jetVelVecC (z t) (w t))
        (MvPolynomial.map ev_t.toRingHom
          (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)) *
            splitKineticQuad ^ m *
            MvPolynomial.C ((4 * shapePotential11) ^ (k / 2 - m)))) =
      (4 * ev_t shapePotential11) ^ (k / 2) *
        MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.aeval_C, map_ofNat]
    change MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) *
        MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom splitKineticQuad) ^ m *
        (4 * ev_t shapePotential11) ^ (k / 2 - m) = _
    rw [hQ_val]
    have hpow : (4 * ev_t shapePotential11) ^ m * (4 * ev_t shapePotential11) ^ (k / 2 - m) =
        (4 * ev_t shapePotential11) ^ (k / 2) := by
      rw [← pow_add]; congr 1; omega
    calc _ = MvPolynomial.aeval (jetVelVecC (z t) (w t))
          (MvPolynomial.map ev_t.toRingHom
            (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) *
          ((4 * ev_t shapePotential11) ^ m *
            (4 * ev_t shapePotential11) ^ (k / 2 - m)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum,
      ← splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetPotDeriv k)]
  dsimp only [ev_t]
  rw [aeval_splitJet17Hom,
      show jetStateC (z t) (w t) = jetCurveC z w t from rfl,
      aeval_jetPotDeriv_eq_zero hSol hcent hI hk t ht,
      Complex.ofReal_zero, mul_zero]

/-- **Combined First-Inertia + Potential-Jet Dichotomy (`0 sorry`):**
At any specialization `ev : JetShapeRing →ₐ[ℂ] ℂ` with `ev shapePotential11 ≠ 0`, any nonzero
`v ∈ ℂ⁶ \ {0}` annihilating `homogJetPoly 1` and `homogPotPoly k` (`∀ k ∈ S`) EITHER:
- satisfies `(ev splitKineticQuad)(v) = 0` (`B = 0`), `(ev (splitJet17Hom (jetInertiaDeriv 1)))(v) = 0`,
  and `(ev (homogeneousComponent k (splitJet17Hom (jetPotDeriv k))))(v) = 0` for all `k ∈ S`, OR
- rescales to `v' ∈ ℂ⁶ \ {0}` satisfying `(ev splitKineticQuad)(v') = 4 * ev shapePotential11`,
  `(ev (splitJet17Hom (jetInertiaDeriv 1)))(v') = 0`, and
  `(ev (splitJet17Hom (jetPotDeriv k)))(v') = 0` for all `k ∈ S`. -/
theorem rectHomogSys_zero_dichotomy
    (ev : JetShapeRing →ₐ[ℂ] ℂ)
    (hU_ne : ev shapePotential11 ≠ 0)
    {v : Fin 6 → ℂ} (hv_ne : v ≠ 0)
    (hI1 : MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom (homogJetPoly 1)) = 0)
    {S : Set ℕ}
    (hPot : ∀ k ∈ S,
      MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom (homogPotPoly k)) = 0) :
    (MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) = 0 ∧
      MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetInertiaDeriv 1))) = 0 ∧
      ∀ k ∈ S, MvPolynomial.aeval v
        (MvPolynomial.map ev.toRingHom
          (MvPolynomial.homogeneousComponent k (splitJet17Hom (jetPotDeriv k)))) = 0) ∨
    (∃ v' : Fin 6 → ℂ, v' ≠ 0 ∧
      MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) =
        4 * ev shapePotential11 ∧
      MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetInertiaDeriv 1))) = 0 ∧
      ∀ k ∈ S, MvPolynomial.aeval v'
        (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetPotDeriv k))) = 0) := by
  have hI1_eq : homogJetPoly 1 = splitJet17Hom (jetInertiaDeriv 1) := by
    have hsum := splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetInertiaDeriv 1)
    unfold homogJetPoly
    have hr : (1 : ℕ) / 2 = 0 := rfl
    rw [hr] at hsum ⊢
    simpa using hsum.symm
  have hI1_raw : MvPolynomial.aeval v
      (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetInertiaDeriv 1))) = 0 := by
    rwa [← hI1_eq]
  have h4U_ne : (4 : ℂ) * ev shapePotential11 ≠ 0 := mul_ne_zero (by norm_num) hU_ne
  by_cases hQ0 : MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) = 0
  · left
    refine ⟨hQ0, hI1_raw, fun k hk => ?_⟩
    have hz := hPot k hk
    unfold homogPotPoly at hz
    rw [map_sum, map_sum, Finset.sum_eq_single 0] at hz
    · simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, map_mul,
        MvPolynomial.map_C, MvPolynomial.aeval_C, map_pow, map_ofNat] at hz
      change MvPolynomial.aeval v
          (MvPolynomial.map ev.toRingHom
            (MvPolynomial.homogeneousComponent k (splitJet17Hom (jetPotDeriv k)))) *
        (4 * ev shapePotential11) ^ (k / 2) = 0 at hz
      exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero (k / 2) h4U_ne)
    · intro m _ hm0
      simp only [map_mul, map_pow, hQ0, zero_pow hm0, mul_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  · right
    let c_target : ℂ := (4 * ev shapePotential11) /
      MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad)
    have hc_ne : c_target ≠ 0 := div_ne_zero h4U_ne hQ0
    obtain ⟨lam, hlam_sq⟩ := IsAlgClosed.isSquare c_target
    have hlam_ne : lam ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hlam_sq; exact hc_ne hlam_sq
    let v' : Fin 6 → ℂ := fun i => lam * v i
    have hv'_ne : v' ≠ 0 := by
      intro hv'0
      apply hv_ne; funext i
      exact (mul_eq_zero.mp (congrFun hv'0 i)).resolve_left hlam_ne
    have hQ_v' : MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) =
        4 * ev shapePotential11 := by
      rw [aeval_smul_of_isHomogeneous (splitKineticQuad_isHomogeneous.map _) lam v]
      calc lam ^ 2 * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad)
          = (lam * lam) * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) := by ring
        _ = c_target * MvPolynomial.aeval v (MvPolynomial.map ev.toRingHom splitKineticQuad) := by
            rw [← hlam_sq]
        _ = 4 * ev shapePotential11 := div_mul_cancel₀ _ hQ0
    have hI1_v' : MvPolynomial.aeval v'
        (MvPolynomial.map ev.toRingHom (splitJet17Hom (jetInertiaDeriv 1))) = 0 := by
      rw [← hI1_eq, aeval_smul_of_isHomogeneous ((homogJetPoly_isHomogeneous 1).map _) lam v,
          hI1, mul_zero]
    refine ⟨v', hv'_ne, hQ_v', hI1_v', fun k hk => ?_⟩
    have hz_v' : MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom (homogPotPoly k)) = 0 := by
      rw [aeval_smul_of_isHomogeneous ((homogPotPoly_isHomogeneous k).map _) lam v,
          hPot k hk, mul_zero]
    unfold homogPotPoly at hz_v'
    rw [map_sum, map_sum] at hz_v'
    have hterm : ∀ m ∈ Finset.range (k / 2 + 1),
        MvPolynomial.aeval v'
          (MvPolynomial.map ev.toRingHom
            (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)) *
              splitKineticQuad ^ m *
              MvPolynomial.C ((4 * shapePotential11) ^ (k / 2 - m)))) =
        (4 * ev shapePotential11) ^ (k / 2) *
          MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) := by
      intro m hm
      rw [Finset.mem_range] at hm
      simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.aeval_C, map_ofNat]
      change MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) *
          MvPolynomial.aeval v' (MvPolynomial.map ev.toRingHom splitKineticQuad) ^ m *
          (4 * ev shapePotential11) ^ (k / 2 - m) = _
      rw [hQ_v']
      have hpow : (4 * ev shapePotential11) ^ m * (4 * ev shapePotential11) ^ (k / 2 - m) =
          (4 * ev shapePotential11) ^ (k / 2) := by
        rw [← pow_add]; congr 1; omega
      calc _ = MvPolynomial.aeval v'
            (MvPolynomial.map ev.toRingHom
              (MvPolynomial.homogeneousComponent (k - 2 * m) (splitJet17Hom (jetPotDeriv k)))) *
            ((4 * ev shapePotential11) ^ m * (4 * ev shapePotential11) ^ (k / 2 - m)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum,
        ← splitJet17Hom_sum_homogeneousComponents (hasVelParityBound_jetPotDeriv k)] at hz_v'
    exact (mul_eq_zero.mp hz_v').resolve_left (pow_ne_zero (k / 2) h4U_ne)

/-- Ring homomorphism evaluating `MvPolynomial (Fin 17) ℝ` along a formal polynomial curve
`γ : Fin 17 → Polynomial ℂ`. -/
noncomputable def evalJetPolyCurve (γ : Fin 17 → Polynomial ℂ) :
    MvPolynomial (Fin 17) ℝ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom) γ

private lemma derivative_evalJetPolyCurve (γ : Fin 17 → Polynomial ℂ)
    (P : MvPolynomial (Fin 17) ℝ) :
    Polynomial.derivative (evalJetPolyCurve γ P) =
      ∑ m : Fin 17,
        evalJetPolyCurve γ (MvPolynomial.pderiv m P) * Polynomial.derivative (γ m) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : evalJetPolyCurve γ (MvPolynomial.C c) = Polynomial.C (c : ℂ) := by
      unfold evalJetPolyCurve; rw [MvPolynomial.eval₂Hom_C]; rfl
    rw [hc, Polynomial.derivative_C]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [MvPolynomial.pderiv_C, map_zero, zero_mul]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.derivative_add, ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p i ihp =>
    have hX : evalJetPolyCurve γ (MvPolynomial.X i) = γ i := by
      unfold evalJetPolyCurve; exact MvPolynomial.eval₂Hom_X' _ γ i
    rw [map_mul, hX, Polynomial.derivative_mul, ihp]
    simp_rw [MvPolynomial.pderiv_mul, map_add, map_mul, hX, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ m : Fin 17,
          evalJetPolyCurve γ (MvPolynomial.pderiv m p) * γ i * Polynomial.derivative (γ m)) =
        (∑ m : Fin 17,
          evalJetPolyCurve γ (MvPolynomial.pderiv m p) * Polynomial.derivative (γ m)) * γ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    have h2 : (∑ m : Fin 17,
          evalJetPolyCurve γ p *
            evalJetPolyCurve γ (MvPolynomial.pderiv m (MvPolynomial.X i : MvPolynomial (Fin 17) ℝ)) *
            Polynomial.derivative (γ m)) =
        evalJetPolyCurve γ p * Polynomial.derivative (γ i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hmi
        have hm0 : MvPolynomial.pderiv m (MvPolynomial.X i : MvPolynomial (Fin 17) ℝ) = 0 :=
          MvPolynomial.pderiv_X_of_ne (Ne.symm hmi)
        rw [hm0, map_zero, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2]

private lemma poly_coeff_mul_congr_right (f g₁ g₂ : Polynomial ℂ) {j : ℕ}
    (h : ∀ i ≤ j, g₁.coeff i = g₂.coeff i) :
    (f * g₁).coeff j = (f * g₂).coeff j := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [h p.2 (by omega)]

/-- **Formal Truncated Power-Series Lie-Derivative Identity (`0 sorry`):**
If `γ : Fin 17 → Polynomial ℂ` satisfies `γ'(T) ≡ jetFlow17(γ(T)) (mod T^K)`, then for every
`P : MvPolynomial (Fin 17) ℝ` and every `k ≤ K`,
`k! * coeff_k(P(γ(T))) = ((polyLieDeriv jetFlow17)^[k] P)(γ(0))`. -/
theorem evalJetPolyCurve_coeff_eq_iterate_polyLieDeriv
    (γ : Fin 17 → Polynomial ℂ) (K : ℕ)
    (hODE : ∀ (m : Fin 17) (j : ℕ), j < K →
      (Polynomial.derivative (γ m)).coeff j = (evalJetPolyCurve γ (jetFlow17 m)).coeff j) :
    ∀ {k : ℕ}, k ≤ K → ∀ (P : MvPolynomial (Fin 17) ℝ),
      (k.factorial : ℂ) * (evalJetPolyCurve γ P).coeff k =
        MvPolynomial.eval₂Hom Complex.ofRealHom (fun m => (γ m).coeff 0)
          ((polyLieDeriv jetFlow17)^[k] P) := by
  have hderiv_step : ∀ (P : MvPolynomial (Fin 17) ℝ) {j : ℕ}, j < K →
      (Polynomial.derivative (evalJetPolyCurve γ P)).coeff j =
        (evalJetPolyCurve γ (polyLieDeriv jetFlow17 P)).coeff j := by
    intro P j hj
    rw [derivative_evalJetPolyCurve]
    unfold polyLieDeriv
    rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
    exact poly_coeff_mul_congr_right _ _ _ fun i hij => hODE m i (by omega)
  intro k
  induction k with
  | zero =>
    intro _ P
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Function.iterate_zero, id_eq]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    let lhsHom : MvPolynomial (Fin 17) ℝ →+* ℂ :=
      (Polynomial.evalRingHom 0).comp (evalJetPolyCurve γ)
    let rhsHom : MvPolynomial (Fin 17) ℝ →+* ℂ :=
      MvPolynomial.eval₂Hom Complex.ofRealHom (fun m => (γ m).coeff 0)
    have heq : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        dsimp only [lhsHom, rhsHom, RingHom.comp_apply, evalJetPolyCurve]
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        simp
      · intro m
        dsimp only [lhsHom, rhsHom, RingHom.comp_apply, evalJetPolyCurve]
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        exact (Polynomial.coeff_zero_eq_eval_zero _).symm
    exact DFunLike.congr_fun heq P
  | succ k ihk =>
    intro hk P
    have hk_lt : k < K := by omega
    have hcoeff_d : (Polynomial.derivative (evalJetPolyCurve γ P)).coeff k =
        ((k : ℂ) + 1) * (evalJetPolyCurve γ P).coeff (k + 1) := by
      rw [Polynomial.coeff_derivative]
      ring
    calc ((k + 1).factorial : ℂ) * (evalJetPolyCurve γ P).coeff (k + 1)
        = (k.factorial : ℂ) * (((k : ℂ) + 1) * (evalJetPolyCurve γ P).coeff (k + 1)) := by
            rw [Nat.factorial_succ]; push_cast; ring
      _ = (k.factorial : ℂ) * (Polynomial.derivative (evalJetPolyCurve γ P)).coeff k := by
            rw [← hcoeff_d]
      _ = (k.factorial : ℂ) * (evalJetPolyCurve γ (polyLieDeriv jetFlow17 P)).coeff k := by
            rw [hderiv_step P hk_lt]
      _ = MvPolynomial.eval₂Hom Complex.ofRealHom (fun m => (γ m).coeff 0)
            ((polyLieDeriv jetFlow17)^[k] (polyLieDeriv jetFlow17 P)) :=
            ihk (by omega) (polyLieDeriv jetFlow17 P)
      _ = MvPolynomial.eval₂Hom Complex.ofRealHom (fun m => (γ m).coeff 0)
            ((polyLieDeriv jetFlow17)^[k + 1] P) := by
            rw [Function.iterate_succ_apply]

end Saari.EqualMass
