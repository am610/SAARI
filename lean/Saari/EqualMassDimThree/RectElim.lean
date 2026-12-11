import Saari.EqualMassDimThree.RectCertsBase
import Saari.EqualMassDimThree.RectCertsP
import Saari.EqualMassDimThree.RectCertsQ

/-!
# Equal-Mass `d = 3`: Complete Nonsquare Rectangle Projective Velocity Elimination & Distance-Ideal Separation (`0 sorry`)

Verified in Lean with `0 sorry` and `0` custom axioms:
1. **`no_projective_velocity_at_nonsquare_unitRect` (`0 sorry`):**
   Combines the 8-equation homogeneous velocity-jet system `rectHomogSys` (degrees
   `![1, 1, 2, 3, 4, 5, 6, 8]`), `rectHomogSys_zero_dichotomy`, `rect_ad_zero_of_first_jet`,
   `rectPotScaled_three_branch_split`, the 2 closed-form zero-kinetic `b = 0` factorizations, and
   all 10 certificate charts (`no_rect_chart_*`) to prove that for every nonsquare rectangle
   `u ∈ Ioo (0 : ℝ) 1` (`u ^ 2 + 2 * u - 1 ≠ 0`), `v = 0` is the ONLY common complex zero
   `v ∈ ℂ⁶` of `rectHomogSys` at `unitRectConfig u`.
2. **`exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect` (`0 sorry`):**
   Applies `projective_nullstellensatz_minor_elimination` to `rectHomogSys`, symmetrizes the
   resulting minor polynomial under `(X 2, X 4) ↦ (-X 2, -X 4)` via complex conjugation of
   Newtonian trajectories, and clears denominators by `(2 * ∏_{e=0}^5 r_e)^D` to produce an
   explicit polynomial `P_dist ∈ distVanishingIdeal a b z` (`⊂ MvPolynomial (Fin 6) ℂ`) satisfying
   `MvPolynomial.aeval (distVec (unitRectConfig u)) P_dist ≠ 0`.
-/

open scoped BigOperators Polynomial
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Closed-Form Zero-Kinetic (`dsq = 0, b = 0`) Factorizations (`0 sorry`) -/

private lemma no_rect_chart_A_p0_b0 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {c q : ℂ}
    (hc : c ≠ 0)
    (hq2 : q ^ 2 = -((1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2))
    (hU2 : rectPotScaled 0 (u : ℂ) 0 c 0 q 6 2 = 0) : False := by
  have hu2 := rectPotScaled_two_zero_of_eq_zero hu (by omega) hU2
  have hid : rectU2Reduced 0 (u : ℂ) 0 c 0 q =
      16 * (u : ℂ) * ((u : ℂ) - 1) ^ 8 * ((u : ℂ) + 1) ^ 6 *
        ((u : ℂ) ^ 8 + 2 * (u : ℂ) ^ 7 + 8 * (u : ℂ) ^ 6 + 18 * (u : ℂ) ^ 5 +
          38 * (u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 3 + 8 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1) *
        c ^ 2 := by
    unfold rectU2Reduced
    linear_combination
      -16 * (u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) ^ 2 + 1) ^ 5 *
        ((u : ℂ) ^ 6 - 3 * (u : ℂ) ^ 4 + 4 * (u : ℂ) ^ 3 + 3 * (u : ℂ) ^ 2 - 1) * hq2
  rw [hid] at hu2
  have hu0 : 0 < u := hu.1
  have hfac_pos : 0 < u ^ 8 + 2 * u ^ 7 + 8 * u ^ 6 + 18 * u ^ 5 +
      38 * u ^ 4 + 18 * u ^ 3 + 8 * u ^ 2 + 2 * u + 1 := by positivity
  have hfac_ne : (u : ℂ) ^ 8 + 2 * (u : ℂ) ^ 7 + 8 * (u : ℂ) ^ 6 + 18 * (u : ℂ) ^ 5 +
      38 * (u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 3 + 8 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1 ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hfac_pos.ne'
  have hne : 16 * (u : ℂ) * ((u : ℂ) - 1) ^ 8 * ((u : ℂ) + 1) ^ 6 *
      ((u : ℂ) ^ 8 + 2 * (u : ℂ) ^ 7 + 8 * (u : ℂ) ^ 6 + 18 * (u : ℂ) ^ 5 +
        38 * (u : ℂ) ^ 4 + 18 * (u : ℂ) ^ 3 + 8 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1) *
      c ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (rect_u_ne_zero hu))
            (pow_ne_zero 8 (rect_u_sub_one_ne_zero hu)))
          (pow_ne_zero 6 (rect_u_add_one_ne_zero hu)))
        hfac_ne)
      (pow_ne_zero 2 hc)
  exact hne hu2

private lemma no_rect_chart_A_mixed_b0 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) {p q : ℂ}
    (hp : p ≠ 0)
    (hq2 : q ^ 2 = -(p ^ 2))
    (hU2 : rectPotScaled 0 (u : ℂ) 0 0 p q 6 2 = 0) : False := by
  have hu2 := rectPotScaled_two_zero_of_eq_zero hu (by omega) hU2
  have hid : rectU2Reduced 0 (u : ℂ) 0 0 p q =
      24 * (u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) ^ 2 + 1) ^ 5 *
        ((u : ℂ) ^ 2 + 2 * (u : ℂ) - 1) *
        ((u : ℂ) ^ 4 - 2 * (u : ℂ) ^ 3 + 2 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1) *
        p ^ 2 := by
    unfold rectU2Reduced
    linear_combination
      -16 * (u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) ^ 2 + 1) ^ 5 *
        ((u : ℂ) ^ 6 - 3 * (u : ℂ) ^ 4 + 4 * (u : ℂ) ^ 3 + 3 * (u : ℂ) ^ 2 - 1) * hq2
  rw [hid] at hu2
  have hne : 24 * (u : ℂ) * ((u : ℂ) - 1) * ((u : ℂ) + 1) * ((u : ℂ) ^ 2 + 1) ^ 5 *
      ((u : ℂ) ^ 2 + 2 * (u : ℂ) - 1) *
      ((u : ℂ) ^ 4 - 2 * (u : ℂ) ^ 3 + 2 * (u : ℂ) ^ 2 + 2 * (u : ℂ) + 1) *
      p ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero
              (mul_ne_zero (mul_ne_zero (by norm_num) (rect_u_ne_zero hu))
                (rect_u_sub_one_ne_zero hu))
              (rect_u_add_one_ne_zero hu))
            (pow_ne_zero 5 (rect_u_sq_add_one_ne_zero u)))
          (rect_u_sq_poly_ne_zero hnsq))
        (rect_u_kpos_ne_zero hu))
      (pow_ne_zero 2 hp)
  exact hne hu2

/-! ## 2. 8-Equation Homogeneous Velocity System & Nonsquare Rectangle Elimination (`0 sorry`) -/

def rectHomogDeg : Fin 8 → ℕ := ![1, 1, 2, 3, 4, 5, 6, 8]

noncomputable def rectHomogSys : Fin 8 → MvPolynomial (Fin 6) JetShapeRing :=
  ![homogJetPoly 1, homogPotPoly 1, homogPotPoly 2, homogPotPoly 3,
    homogPotPoly 4, homogPotPoly 5, homogPotPoly 6, homogPotPoly 8]

lemma rectHomogSys_isHomogeneous (i : Fin 8) :
    (rectHomogSys i).IsHomogeneous (rectHomogDeg i) := by
  fin_cases i
  · exact homogJetPoly_isHomogeneous 1
  · exact homogPotPoly_isHomogeneous 1
  · exact homogPotPoly_isHomogeneous 2
  · exact homogPotPoly_isHomogeneous 3
  · exact homogPotPoly_isHomogeneous 4
  · exact homogPotPoly_isHomogeneous 5
  · exact homogPotPoly_isHomogeneous 6
  · exact homogPotPoly_isHomogeneous 8

lemma aeval_rectHomogSys_on_trajectory
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    jetVelVecC (z t) (w t) ≠ 0 ∧
    ∀ i : Fin 8, MvPolynomial.aeval (jetVelVecC (z t) (w t))
      (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (z t))).toRingHom (rectHomogSys i)) = 0 := by
  obtain ⟨hv_ne, hI_all⟩ := aeval_homogJetPoly_on_trajectory hSol hcent hI ht
  refine ⟨hv_ne, fun i => ?_⟩
  fin_cases i
  · exact hI_all 1
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 1) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 2) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 3) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 4) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 5) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 6) (by omega)
  · exact aeval_homogPotPoly_on_trajectory hSol hcent hI ht (k := 8) (by omega)

private lemma rect_scale_factor_ne_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    rectScaleL u ^ (3 * k) /
      ((2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2)) ^ (5 * k + 1)) ≠ 0 := by
  have hd_ne : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
    have : 1 + u ^ 2 ≠ 0 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr this
  have hM0_ne : 2 * (1 - (u : ℂ) ^ 2) * (2 * (u : ℂ)) * (1 + (u : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (rect_one_sub_u_sq_ne_zero hu))
        (mul_ne_zero (by norm_num) (rect_u_ne_zero hu)))
      hd_ne
  exact div_ne_zero (pow_ne_zero _ (rectScaleL_ne_zero u)) (pow_ne_zero _ hM0_ne)

set_option maxHeartbeats 800000 in
/-- **Unconditional Complex Projective Velocity Elimination at Every Nonsquare Rectangle (`0 sorry`):**
At any nonsquare rectangle `unitRectConfig u` (`u ∈ Ioo (0 : ℝ) 1`, `u ^ 2 + 2 * u - 1 ≠ 0`),
the 8 homogeneous velocity polynomials `rectHomogSys` admit only the trivial common zero `v = 0`
in `ℂ⁶`. -/
theorem no_projective_velocity_at_nonsquare_unitRect {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) (v : Fin 6 → ℂ)
    (hv_zero : ∀ i : Fin 8,
      MvPolynomial.aeval v
        (MvPolynomial.map (MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))).toRingHom
          (rectHomogSys i)) = 0) :
    v = 0 := by
  by_contra hv_ne
  let ev_star : JetShapeRing →ₐ[ℂ] ℂ := MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))
  let S_idx : Set ℕ := {1, 2, 3, 4, 5, 6, 8}
  have hPot_S : ∀ k ∈ S_idx,
      MvPolynomial.aeval v (MvPolynomial.map ev_star.toRingHom (homogPotPoly k)) = 0 := by
    intro k hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv_zero 1
    · exact hv_zero 2
    · exact hv_zero 3
    · exact hv_zero 4
    · exact hv_zero 5
    · exact hv_zero 6
    · exact hv_zero 7
  have hdich := rectHomogSys_zero_dichotomy ev_star
    (aeval_shapePotential11_unitRect_ne_zero hu) hv_ne (hv_zero 0) hPot_S
  have hy3_ne : (2 * (u : ℂ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (by norm_num) (rect_u_ne_zero hu))
  rcases hdich with ⟨hQ0, hI1, hTop⟩ | ⟨v', hv'_ne, hQ_vir, hI1', hFull⟩
  · -- Case A (`dsq = 0`, zero kinetic energy):
    obtain ⟨a, d, b, c, p, q, rfl, hnz_iff⟩ := exists_rectVelVec_params hu v
    have hU1_raw : MvPolynomial.aeval (rectVelVec u a d b c p q)
        (MvPolynomial.map ev_star.toRingHom (splitJet17Hom (jetPotDeriv 1))) = 0 := by
      have h := hTop 1 (by simp [S_idx])
      rwa [homogeneousComponent_one_jetPotDeriv_one] at h
    obtain ⟨ha0, hd0⟩ := rect_ad_zero_of_first_jet hu hnsq hI1 hU1_raw
    have hsome4 : b ≠ 0 ∨ c ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 := by
      rcases hnz_iff.mp hv_ne with h | h | h | h | h | h
      · exact absurd ha0 h
      · exact absurd hd0 h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    subst ha0; subst hd0
    have hkin0 : 4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2 = 0 := by
      rw [aeval_splitKineticQuad_unitRect_ad_zero hu] at hQ0
      have h32_ne : (32 : ℂ) * (1 + (u : ℂ) ^ 2) ≠ 0 := by
        have hd : 1 + u ^ 2 ≠ 0 := by positivity
        exact mul_ne_zero (by norm_num) (by simpa using Complex.ofReal_ne_zero.mpr hd)
      exact (mul_eq_zero.mp hQ0).resolve_left h32_ne
    have hpotA : ∀ k ∈ S_idx, ∀ {K : ℕ}, k ≤ K →
        rectPotScaled 0 (u : ℂ) b c p q K k = 0 := by
      intro k hk K hkK
      have h := hTop k hk
      rw [aeval_homogComponent_jetPotDeriv_unitRect_ad_zero hu b c p q hkK] at h
      exact (mul_eq_zero.mp h).resolve_left (rect_scale_factor_ne_zero hu k)
    have hU2_6 := hpotA 2 (by simp [S_idx]) (K := 6) (by omega)
    have hU3_6 := hpotA 3 (by simp [S_idx]) (K := 6) (by omega)
    have hU4_6 := hpotA 4 (by simp [S_idx]) (K := 6) (by omega)
    have hU6_6 := hpotA 6 (by simp [S_idx]) (K := 6) (by omega)
    have hpotA_scale : ∀ (lam : ℂ) {K k : ℕ}, k ≤ K →
        rectPotScaled 0 (u : ℂ) b c p q K k = 0 →
        rectPotScaled 0 (u : ℂ) (lam * b) (lam * c) (lam * p) (lam * q) K k = 0 := by
      intro lam K k hkK h0
      have hh := rectPotScaled_homog lam 0 (u : ℂ) b c p q K k hkK
      simp only [mul_zero] at hh
      rw [hh, h0, mul_zero]
    rcases rectPotScaled_three_branch_split hu (by omega) hU3_6 with rfl | rfl | hlin
    · -- Branch A1: `p = 0`
      by_cases hb : b = 0
      · subst hb
        have hc_ne : c ≠ 0 := by
          intro hc0
          subst hc0
          have hq2 : q ^ 2 = 0 := by linear_combination hkin0
          have hq0 : q = 0 := sq_eq_zero_iff.mp hq2
          rcases hsome4 with h | h | h | h
          · exact h rfl
          · exact h rfl
          · exact h rfl
          · exact h hq0
        have hq2 : q ^ 2 = -((1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2) := by
          linear_combination hkin0
        exact no_rect_chart_A_p0_b0 hu hc_ne hq2 hU2_6
      · let t : ℂ := b⁻¹ * c
        let q' : ℂ := b⁻¹ * q
        have hb1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
        have h0 : b⁻¹ * 0 = 0 := mul_zero _
        have h2 := hpotA_scale b⁻¹ (K := 6) (k := 2) (by omega) hU2_6
        have h4 := hpotA_scale b⁻¹ (K := 6) (k := 4) (by omega) hU4_6
        have h6 := hpotA_scale b⁻¹ (K := 6) (k := 6) (by omega) hU6_6
        rw [hb1, h0] at h2 h4 h6
        have hq'2 : q' ^ 2 = -(4 * (u : ℂ) ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * t ^ 2) := by
          dsimp only [t, q']
          have hinv2 : b⁻¹ ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hb1, one_pow]
          linear_combination (b⁻¹ ^ 2) * hkin0 - 4 * (u : ℂ) ^ 2 * hinv2
        exact no_rect_chart_A_p_zero_bnz hu hnsq hq'2 h2 h4 h6
    · -- Branch A2: `q = 0`
      by_cases hb : b = 0
      · subst hb
        have hc_ne : c ≠ 0 := by
          intro hc0
          subst hc0
          have hp2 : p ^ 2 = 0 := by linear_combination hkin0
          have hp0 : p = 0 := sq_eq_zero_iff.mp hp2
          rcases hsome4 with h | h | h | h
          · exact h rfl
          · exact h rfl
          · exact h hp0
          · exact h rfl
        let p' : ℂ := c⁻¹ * p
        have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_ne
        have h0 : c⁻¹ * 0 = 0 := mul_zero _
        have hU2_4 := hpotA 2 (by simp [S_idx]) (K := 4) (by omega)
        have hU4_4 := hpotA 4 (by simp [S_idx]) (K := 4) (by omega)
        have h2 := hpotA_scale c⁻¹ (K := 4) (k := 2) (by omega) hU2_4
        have h4 := hpotA_scale c⁻¹ (K := 4) (k := 4) (by omega) hU4_4
        rw [hc1, h0] at h2 h4
        have hp'2 : p' ^ 2 = -((1 - (u : ℂ) ^ 2) ^ 2) := by
          dsimp only [p']
          have hinv2 : c⁻¹ ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, hc1, one_pow]
          linear_combination (c⁻¹ ^ 2) * hkin0 - (1 - (u : ℂ) ^ 2) ^ 2 * hinv2
        exact no_rect_chart_A_q0_b0 hu hnsq hp'2 h2 h4
      · let t : ℂ := b⁻¹ * c
        let p' : ℂ := b⁻¹ * p
        have hb1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
        have h0 : b⁻¹ * 0 = 0 := mul_zero _
        have h2 := hpotA_scale b⁻¹ (K := 6) (k := 2) (by omega) hU2_6
        have h4 := hpotA_scale b⁻¹ (K := 6) (k := 4) (by omega) hU4_6
        have h6 := hpotA_scale b⁻¹ (K := 6) (k := 6) (by omega) hU6_6
        rw [hb1, h0] at h2 h4 h6
        have hp'2 : p' ^ 2 = -(4 * (u : ℂ) ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * t ^ 2) := by
          dsimp only [t, p']
          have hinv2 : b⁻¹ ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hb1, one_pow]
          linear_combination (b⁻¹ ^ 2) * hkin0 - 4 * (u : ℂ) ^ 2 * hinv2
        exact no_rect_chart_A_q_zero_bnz hu hnsq hp'2 h2 h4 h6
    · -- Branch A3: `(1 - u^2)^3 * b + (2 * u)^3 * c = 0`
      by_cases hb : b = 0
      · subst hb
        have hc0 : c = 0 := by
          rw [mul_zero, zero_add] at hlin
          exact (mul_eq_zero.mp hlin).resolve_left hy3_ne
        subst hc0
        have hp_ne : p ≠ 0 := by
          intro hp0
          subst hp0
          have hq2 : q ^ 2 = 0 := by linear_combination hkin0
          have hq0 : q = 0 := sq_eq_zero_iff.mp hq2
          rcases hsome4 with h | h | h | h
          · exact h rfl
          · exact h rfl
          · exact h rfl
          · exact h hq0
        have hq2 : q ^ 2 = -(p ^ 2) := by linear_combination hkin0
        exact no_rect_chart_A_mixed_b0 hu hnsq hp_ne hq2 hU2_6
      · let β : ℂ := b / (2 * (u : ℂ)) ^ 3
        have hβ_ne : β ≠ 0 := div_ne_zero hb hy3_ne
        have hb_eq : β⁻¹ * b = (2 * (u : ℂ)) ^ 3 := by
          dsimp only [β]; field_simp [hb, hy3_ne]
        have hc_eq : β⁻¹ * c = -(1 - (u : ℂ) ^ 2) ^ 3 := by
          dsimp only [β]
          have hc_mul : (2 * (u : ℂ)) ^ 3 * c = -(1 - (u : ℂ) ^ 2) ^ 3 * b := by
            linear_combination hlin
          field_simp [hb, hy3_ne]
          linear_combination hc_mul
        let p' : ℂ := β⁻¹ * p
        let q' : ℂ := β⁻¹ * q
        have h2 := hpotA_scale β⁻¹ (K := 6) (k := 2) (by omega) hU2_6
        have h4 := hpotA_scale β⁻¹ (K := 6) (k := 4) (by omega) hU4_6
        have h6 := hpotA_scale β⁻¹ (K := 6) (k := 6) (by omega) hU6_6
        rw [hb_eq, hc_eq] at h2 h4 h6
        have hkin' : 4 * (u : ℂ) ^ 2 * ((2 * (u : ℂ)) ^ 3) ^ 2 +
            (1 - (u : ℂ) ^ 2) ^ 2 * (-(1 - (u : ℂ) ^ 2) ^ 3) ^ 2 + p' ^ 2 + q' ^ 2 = 0 := by
          dsimp only [p', q']
          rw [← hb_eq, ← hc_eq]
          linear_combination (β⁻¹ ^ 2) * hkin0
        exact no_rect_chart_A_mixed_bnz hu hnsq hkin' h2 h4 h6
  · -- Case B (`dsq = 1`, nonzero kinetic energy rescaled to virial):
    obtain ⟨a, d, b, c, p, q, rfl, _⟩ := exists_rectVelVec_params hu v'
    obtain ⟨ha0, hd0⟩ := rect_ad_zero_of_first_jet hu hnsq hI1' (hFull 1 (by simp [S_idx]))
    subst ha0; subst hd0
    have hvir_eq := virial_eq_unitRect_ad_zero hu hQ_vir
    have hvir0 : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
        (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2 + q ^ 2) -
        (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := sub_eq_zero.mpr hvir_eq
    have hpotB : ∀ k ∈ S_idx, ∀ {K : ℕ}, k ≤ K →
        rectPotScaled 1 (u : ℂ) b c p q K k = 0 := by
      intro k hk K hkK
      have h := hFull k hk
      rw [aeval_jetPotDeriv_unitRect_ad_zero hu b c p q hkK] at h
      exact (mul_eq_zero.mp h).resolve_left (rect_scale_factor_ne_zero hu k)
    have hU2_6 := hpotB 2 (by simp [S_idx]) (K := 6) (by omega)
    have hU3_6 := hpotB 3 (by simp [S_idx]) (K := 6) (by omega)
    have hU4_6 := hpotB 4 (by simp [S_idx]) (K := 6) (by omega)
    have hU5_6 := hpotB 5 (by simp [S_idx]) (K := 6) (by omega)
    have hU6_6 := hpotB 6 (by simp [S_idx]) (K := 6) (by omega)
    have hU2_8 := hpotB 2 (by simp [S_idx]) (K := 8) (by omega)
    have hU4_8 := hpotB 4 (by simp [S_idx]) (K := 8) (by omega)
    have hU6_8 := hpotB 6 (by simp [S_idx]) (K := 8) (by omega)
    have hU8_8 := hpotB 8 (by simp [S_idx]) (K := 8) (by omega)
    have hp0_case : p = 0 → False := by
      rintro rfl
      by_cases hb : b = 0
      · subst hb
        have hvir_b0 : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
            ((1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + q ^ 2) - (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := by
          linear_combination hvir0
        exact no_rect_chart_B_p0_b0 hu hnsq hvir_b0 hU2_6 hU4_6 hU6_6
      · let t : ℂ := c / b
        have htb : t * b = c := div_mul_cancel₀ c hb
        rw [← htb] at hvir0 hU2_8 hU4_8 hU6_8 hU8_8
        have hvir_t : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
            (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * (t * b) ^ 2 + q ^ 2) -
            (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := by
          linear_combination hvir0
        exact no_rect_chart_B_p_zero_bnz hu hnsq hb hvir_t hU2_8 hU4_8 hU6_8 hU8_8
    have hq0_case : q = 0 → False := by
      rintro rfl
      by_cases hb : b = 0
      · subst hb
        have hvir_b0 : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
            ((1 - (u : ℂ) ^ 2) ^ 2 * c ^ 2 + p ^ 2) - (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := by
          linear_combination hvir0
        exact no_rect_chart_B_q0_b0 hu hnsq hvir_b0 hU2_6 hU4_6 hU6_6
      · let t : ℂ := c / b
        have htb : t * b = c := div_mul_cancel₀ c hb
        rw [← htb] at hvir0 hU2_8 hU4_8 hU6_8 hU8_8
        have hvir_t : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
            (4 * (u : ℂ) ^ 2 * b ^ 2 + (1 - (u : ℂ) ^ 2) ^ 2 * (t * b) ^ 2 + p ^ 2) -
            (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := by
          linear_combination hvir0
        exact no_rect_chart_B_q_zero_bnz hu hnsq hb hvir_t hU2_8 hU4_8 hU6_8 hU8_8
    rcases rectPotScaled_three_branch_split hu (by omega) hU3_6 with hp0 | hq0 | hlin
    · exact hp0_case hp0
    · exact hq0_case hq0
    · by_cases hp : p = 0
      · exact hp0_case hp
      · by_cases hq : q = 0
        · exact hq0_case hq
        · by_cases hb : b = 0
          · subst hb
            have hc0 : c = 0 := by
              rw [mul_zero, zero_add] at hlin
              exact (mul_eq_zero.mp hlin).resolve_left hy3_ne
            subst hc0
            have hvir_m0 : 8 * (u : ℂ) * (1 - (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2) *
                (p ^ 2 + q ^ 2) - (1 + 4 * (u : ℂ) - (u : ℂ) ^ 4) = 0 := by
              linear_combination hvir0
            exact no_rect_chart_B_mixed_b0 hu hnsq hvir_m0 hU2_6 hU4_6 hU6_6
          · let β : ℂ := b / (2 * (u : ℂ)) ^ 3
            have hβ_ne : β ≠ 0 := div_ne_zero hb hy3_ne
            have hb_eq : (2 * (u : ℂ)) ^ 3 * β = b := mul_div_cancel₀ b hy3_ne
            have hc_eq : -(1 - (u : ℂ) ^ 2) ^ 3 * β = c :=
              mul_left_cancel₀ hy3_ne
                (by linear_combination -(1 - (u : ℂ) ^ 2) ^ 3 * hb_eq - hlin)
            rw [← hb_eq, ← hc_eq] at hvir0 hU2_6 hU4_6 hU5_6 hU6_6
            exact no_rect_chart_B_mixed_bnz hu hnsq hβ_ne hp hq hvir0 hU2_6 hU4_6 hU5_6 hU6_6

/-! ## 3. Complex-Conjugation Orientation Symmetrization & Distance-Polynomial Clearing (`0 sorry`) -/

/-- Pairwise distance vector `(r_0, ..., r_5) ∈ ℂ⁶` at configuration `z : Fin 4 → ℂ`. -/
noncomputable def distVec (z : Fin 4 → ℂ) : Fin 6 → ℂ :=
  fun e => (distEdge z e : ℂ)

/-- Vanishing ideal in `ℂ[r_0, ..., r_5]` of the pairwise distance curve `t ↦ distVec (z t)`. -/
noncomputable def distVanishingIdeal (a b : ℝ) (z : ℝ → Fin 4 → ℂ) :
    Ideal (MvPolynomial (Fin 6) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ ((distVec ∘ z) '' Ioo a b)

private lemma star_isNewtonianSolutionC
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w) :
    IsNewtonianSolutionC 1 m4 a b
      (fun t i => starRingEnd ℂ (z t i))
      (fun t i => starRingEnd ℂ (w t i)) where
  hab := hSol.hab
  hG := hSol.hG
  hm := hSol.hm
  collisionFree t ht i j hij := hSol.collisionFree t ht (Complex.conjCLE.injective hij)
  hasDeriv_pos t ht i :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hSol.hasDeriv_pos t ht i)
  hasDeriv_vel t ht i := by
    have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hSol.hasDeriv_vel t ht i)
    have hacc : newtonianAccelC 1 m4 (fun j => starRingEnd ℂ (z t j)) i =
        starRingEnd ℂ (newtonianAccelC 1 m4 (z t) i) := by
      unfold newtonianAccelC
      have hn : ∀ j, ‖starRingEnd ℂ (z t j) - starRingEnd ℂ (z t i)‖ = ‖z t j - z t i‖ :=
        fun j => by rw [← map_sub, Complex.norm_conj]
      simp only [hn]
      rw [map_mul, Complex.conj_ofReal, _root_.map_sum (starRingEnd ℂ)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_sub]
    rw [hacc]
    exact hd

private lemma star_centerOfMassC_zero {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    centerOfMassC m4 (fun i => starRingEnd ℂ (z i)) = 0 := by
  have h : centerOfMassC m4 (fun i => starRingEnd ℂ (z i)) =
      starRingEnd ℂ (centerOfMassC m4 z) := by
    unfold centerOfMassC totalMass m4
    simp only [map_mul, map_inv₀, map_sum, Complex.conj_ofReal]
  rw [h, hc, map_zero]

private lemma star_momentOfInertiaC_eq {z : Fin 4 → ℂ} (hc : centerOfMassC m4 z = 0) :
    momentOfInertiaC m4 (fun i => starRingEnd ℂ (z i)) = momentOfInertiaC m4 z := by
  rw [unit4_inertia_eq (star_centerOfMassC_zero hc), unit4_inertia_eq hc]
  simp only [Complex.norm_conj]

private noncomputable def mirrorVar11 (k : Fin 11) : JetShapeRing :=
  if k = 2 ∨ k = 4 then -MvPolynomial.X k else MvPolynomial.X k

private noncomputable def mirrorShapeAlgHom : JetShapeRing →ₐ[ℂ] JetShapeRing :=
  MvPolynomial.aeval mirrorVar11

private lemma mirrorShapeAlgHom_involutive (P : JetShapeRing) :
    mirrorShapeAlgHom (mirrorShapeAlgHom P) = P := by
  have hcomp : mirrorShapeAlgHom.comp mirrorShapeAlgHom = AlgHom.id ℂ JetShapeRing := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, mirrorShapeAlgHom, MvPolynomial.aeval_X, mirrorVar11]
    split_ifs with h <;> simp [mirrorVar11, h]
  exact DFunLike.congr_fun hcomp P

private def mirrorShapeVec (s : Fin 11 → ℂ) (k : Fin 11) : ℂ :=
  if k = 2 ∨ k = 4 then -s k else s k

private lemma aeval_mirrorShapeAlgHom (s : Fin 11 → ℂ) (P : JetShapeRing) :
    MvPolynomial.aeval s (mirrorShapeAlgHom P) = MvPolynomial.aeval (mirrorShapeVec s) P := by
  have hcomp : (MvPolynomial.aeval s).comp mirrorShapeAlgHom =
      MvPolynomial.aeval (mirrorShapeVec s) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, mirrorShapeAlgHom, MvPolynomial.aeval_X, mirrorVar11, mirrorShapeVec]
    split_ifs <;> simp
  exact DFunLike.congr_fun hcomp P

private lemma jetShapeVecC_star (z : Fin 4 → ℂ) :
    jetShapeVecC (fun i => starRingEnd ℂ (z i)) = mirrorShapeVec (jetShapeVecC z) := by
  have hax : jetFrameAxis (fun i => starRingEnd ℂ (z i)) =
      starRingEnd ℂ (jetFrameAxis z) := by
    unfold jetFrameAxis
    rw [← map_sub, Complex.norm_conj, map_mul, Complex.conj_ofReal]
  have hdot_conj : ∀ u v : ℂ, dotC (starRingEnd ℂ u) (starRingEnd ℂ v) = dotC u v := by
    intro u v; unfold dotC; simp
  have hwedge_conj : ∀ u v : ℂ, wedgeC (starRingEnd ℂ u) (starRingEnd ℂ v) = -wedgeC u v := by
    intro u v; unfold wedgeC; simp; ring
  funext k
  fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jetShapeVecC, mirrorShapeVec]
  · simp [← map_sub]
  · simp [hax, ← map_sub, hdot_conj]
  · simp [hax, ← map_sub, hwedge_conj]
  · simp [hax, ← map_sub, hdot_conj]
  · simp [hax, ← map_sub, hwedge_conj]
  · simp [← map_sub]
  · simp [← map_sub]
  · simp [← map_sub]
  · simp [← map_sub]
  · simp [← map_sub]
  · simp [← map_sub]

private lemma mirrorShapeAlgHom_monomial (α : Fin 11 →₀ ℕ) (c : ℂ) :
    mirrorShapeAlgHom (MvPolynomial.monomial α c) =
      MvPolynomial.monomial α (((-1 : ℂ) ^ (α 2 + α 4)) * c) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : mirrorShapeAlgHom (MvPolynomial.C c) = MvPolynomial.C c := by
    unfold mirrorShapeAlgHom; simp
  rw [hC, Finsupp.prod, map_prod]
  have hfac : ∀ k ∈ α.support,
      mirrorShapeAlgHom (MvPolynomial.X k ^ α k) =
        MvPolynomial.C (if k = 2 ∨ k = 4 then (-1 : ℂ) ^ (α k) else 1) *
          MvPolynomial.X k ^ α k := by
    intro k _
    rw [map_pow]
    dsimp only [mirrorShapeAlgHom]
    rw [MvPolynomial.aeval_X]
    dsimp only [mirrorVar11]
    split_ifs with h
    · have hneg : (-MvPolynomial.X k : JetShapeRing) = MvPolynomial.C (-1 : ℂ) * MvPolynomial.X k := by
        simp
      rw [hneg, mul_pow, ← MvPolynomial.C_pow]
    · simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← map_prod]
  have hsign : (∏ k ∈ α.support, (if k = 2 ∨ k = 4 then (-1 : ℂ) ^ α k else 1)) =
      (-1 : ℂ) ^ (α 2 + α 4) := by
    have huniv : (∏ k ∈ α.support, (if k = 2 ∨ k = 4 then (-1 : ℂ) ^ α k else 1)) =
        ∏ k : Fin 11, (if k = 2 ∨ k = 4 then (-1 : ℂ) ^ α k else 1) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hnot => ?_
      rw [Finsupp.notMem_support_iff.mp hnot]
      split_ifs <;> simp
    rw [huniv, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
    simp [pow_add]
  rw [hsign]
  calc MvPolynomial.C c * (MvPolynomial.C ((-1 : ℂ) ^ (α 2 + α 4)) * ∏ x ∈ α.support, MvPolynomial.X x ^ α x)
      = MvPolynomial.C ((-1 : ℂ) ^ (α 2 + α 4) * c) * α.prod (fun x e => MvPolynomial.X x ^ e) := by
        rw [MvPolynomial.C_mul, Finsupp.prod]; ring
    _ = MvPolynomial.monomial α (((-1 : ℂ) ^ (α 2 + α 4)) * c) :=
        MvPolynomial.monomial_eq.symm

private lemma support_parity_of_mirrorShape_fixed {P : JetShapeRing}
    (hfix : mirrorShapeAlgHom P = P) {α : Fin 11 →₀ ℕ} (hα : α ∈ P.support) :
    (α 2 + α 4) % 2 = 0 := by
  have hsum : mirrorShapeAlgHom P =
      ∑ β ∈ P.support, mirrorShapeAlgHom (MvPolynomial.monomial β (P.coeff β)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hc_eq := congrArg (fun Q : JetShapeRing => Q.coeff α) (hfix.symm.trans hsum)
  rw [MvPolynomial.coeff_sum] at hc_eq
  simp_rw [mirrorShapeAlgHom_monomial, MvPolynomial.coeff_monomial] at hc_eq
  rw [Finset.sum_eq_single α
    (fun β _ hβα => ite_eq_right hβα)
    (fun hnot => absurd hα hnot), ite_eq_left rfl] at hc_eq
  have hc_ne : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  by_contra hodd
  have hmod1 : (α 2 + α 4) % 2 = 1 := by omega
  have hneg1 : (-1 : ℂ) ^ (α 2 + α 4) = -1 :=
    (Nat.odd_iff.mpr hmod1).neg_one_pow
  rw [hneg1] at hc_eq
  have h2c : (2 : ℂ) * P.coeff α = 0 := by linear_combination hc_eq
  exact hc_ne ((mul_eq_zero.mp h2c).resolve_left two_ne_zero)

/-! ### Explicit Denominator-Cleared Distance Polynomials in `ℂ[r_0, ..., r_5]` -/

private noncomputable def distProd6 : MvPolynomial (Fin 6) ℂ :=
  2 * ∏ e : Fin 6, MvPolynomial.X e

private noncomputable def distProdSkip (e₀ : Fin 6) : MvPolynomial (Fin 6) ℂ :=
  ∏ e ∈ Finset.univ.erase e₀, MvPolynomial.X e

private noncomputable def clearedShapeCoord : Fin 11 → MvPolynomial (Fin 6) ℂ
  | 0 => distProd6 * MvPolynomial.X 2
  | 1 => distProdSkip 2 * (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 4 ^ 2 - MvPolynomial.X 0 ^ 2)
  | 2 => 0
  | 3 => distProdSkip 2 * (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 5 ^ 2 - MvPolynomial.X 1 ^ 2)
  | 4 => 0
  | 5 => 2 * distProdSkip 0
  | 6 => 2 * distProdSkip 1
  | 7 => 2 * distProdSkip 2
  | 8 => 2 * distProdSkip 3
  | 9 => 2 * distProdSkip 4
  | 10 => 2 * distProdSkip 5

private noncomputable def clearedWedge22 : MvPolynomial (Fin 6) ℂ :=
  (distProd6 * MvPolynomial.X 4) ^ 2 - (clearedShapeCoord 1) ^ 2

private noncomputable def clearedWedge44 : MvPolynomial (Fin 6) ℂ :=
  (distProd6 * MvPolynomial.X 5) ^ 2 - (clearedShapeCoord 3) ^ 2

private noncomputable def clearedWedge24 : MvPolynomial (Fin 6) ℂ :=
  distProd6 * (∏ e : Fin 6, MvPolynomial.X e) *
      (MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2 - MvPolynomial.X 3 ^ 2) -
    clearedShapeCoord 1 * clearedShapeCoord 3

private def nonWedgeFinset11 : Finset (Fin 11) :=
  {0, 1, 3, 5, 6, 7, 8, 9, 10}

private noncomputable def clearedShapeMonomial (D : ℕ) (α : Fin 11 →₀ ℕ) :
    MvPolynomial (Fin 6) ℂ :=
  distProd6 ^ (D - α.degree) *
    (∏ k ∈ nonWedgeFinset11, clearedShapeCoord k ^ (α k)) *
    (clearedWedge22 ^ (α 2 / 2) * clearedWedge44 ^ (α 4 / 2) *
      if α 2 % 2 = 1 then clearedWedge24 else 1)

private noncomputable def clearOrientationSymPoly (P : JetShapeRing) :
    MvPolynomial (Fin 6) ℂ :=
  let D : ℕ := P.support.sup Finsupp.degree
  ∑ α ∈ P.support, MvPolynomial.C (P.coeff α) * clearedShapeMonomial D α

private lemma aeval_distVec_clearedShape {z : Fin 4 → ℂ} (hcoll : Function.Injective z) :
    let M : ℂ := MvPolynomial.aeval (distVec z) distProd6
    M ≠ 0 ∧
    (∀ k ∈ nonWedgeFinset11,
      MvPolynomial.aeval (distVec z) (clearedShapeCoord k) = M * jetShapeVecC z k) ∧
    MvPolynomial.aeval (distVec z) clearedWedge22 = (M * jetShapeVecC z 2) ^ 2 ∧
    MvPolynomial.aeval (distVec z) clearedWedge44 = (M * jetShapeVecC z 4) ^ 2 ∧
    MvPolynomial.aeval (distVec z) clearedWedge24 =
      (M * jetShapeVecC z 2) * (M * jetShapeVecC z 4) := by
  have hr_pos : ∀ e : Fin 6, 0 < distEdge z e := fun e =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hcoll.ne (sqDistPair_fst_ne_snd e).symm))
  have hr_ne : ∀ e : Fin 6, distVec z e ≠ 0 := fun e =>
    Complex.ofReal_ne_zero.mpr (hr_pos e).ne'
  let M : ℂ := MvPolynomial.aeval (distVec z) distProd6
  have hM_eq : M = 2 * ∏ e : Fin 6, distVec z e := by
    dsimp [M, distProd6]; rw [map_mul, map_ofNat, map_prod]; simp
  have hM_ne : M ≠ 0 := by
    rw [hM_eq]
    exact mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ => hr_ne e)
  have hskip : ∀ e₀ : Fin 6,
      MvPolynomial.aeval (distVec z) (distProdSkip e₀) * distVec z e₀ =
        ∏ e : Fin 6, distVec z e := by
    intro e₀
    unfold distProdSkip
    rw [map_prod]
    simp only [MvPolynomial.aeval_X]
    exact Finset.prod_erase_mul Finset.univ (distVec z) (Finset.mem_univ e₀)
  -- Geometric dot/wedge identities with unit vector `ax = jetFrameAxis z`:
  have hne03 : z 0 ≠ z 3 := hcoll.ne (by decide)
  let ax : ℂ := jetFrameAxis z
  have hax_norm2 : ‖ax‖ ^ 2 = 1 := by
    have hpos03 : 0 < ‖z 0 - z 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne03)
    dsimp only [ax, jetFrameAxis]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos03.le),
        inv_mul_cancel₀ hpos03.ne', one_pow]
  have hr_norm :
      distEdge z 0 = ‖z 1 - z 0‖ ∧
      distEdge z 1 = ‖z 2 - z 0‖ ∧
      distEdge z 2 = ‖z 0 - z 3‖ ∧
      distEdge z 3 = ‖z 2 - z 1‖ ∧
      distEdge z 4 = ‖z 1 - z 3‖ ∧
      distEdge z 5 = ‖z 2 - z 3‖ := by
    dsimp only [distEdge, sqDistPair, Matrix.cons_val]
    refine ⟨rfl, rfl, norm_sub_rev _ _, rfl, norm_sub_rev _ _, norm_sub_rev _ _⟩
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := hr_norm
  have hdot1 : 2 * distEdge z 2 * dotC ax (z 1 - z 3) =
      distEdge z 2 ^ 2 + distEdge z 4 ^ 2 - distEdge z 0 ^ 2 := by
    have hpos2 : 0 < distEdge z 2 := hr_pos 2
    rw [hd0, hd2, hd4]
    dsimp only [ax, jetFrameAxis]
    have hmul : 2 * ‖z 0 - z 3‖ *
        dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 1 - z 3) =
        2 * dotC (z 0 - z 3) (z 1 - z 3) := by
      have hlin : dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 1 - z 3) =
          (‖z 0 - z 3‖)⁻¹ * dotC (z 0 - z 3) (z 1 - z 3) := by
        unfold dotC; simp; ring
      rw [hlin]
      have hne : ‖z 0 - z 3‖ ≠ 0 := by rw [← hd2]; exact hpos2.ne'
      field_simp [hne]
    rw [hmul]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]
    ring
  have hdot3 : 2 * distEdge z 2 * dotC ax (z 2 - z 3) =
      distEdge z 2 ^ 2 + distEdge z 5 ^ 2 - distEdge z 1 ^ 2 := by
    have hpos2 : 0 < distEdge z 2 := hr_pos 2
    rw [hd1, hd2, hd5]
    dsimp only [ax, jetFrameAxis]
    have hmul : 2 * ‖z 0 - z 3‖ *
        dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 2 - z 3) =
        2 * dotC (z 0 - z 3) (z 2 - z 3) := by
      have hlin : dotC ((((‖z 0 - z 3‖)⁻¹ : ℝ) : ℂ) * (z 0 - z 3)) (z 2 - z 3) =
          (‖z 0 - z 3‖)⁻¹ * dotC (z 0 - z 3) (z 2 - z 3) := by
        unfold dotC; simp; ring
      rw [hlin]
      have hne : ‖z 0 - z 3‖ ≠ 0 := by rw [← hd2]; exact hpos2.ne'
      field_simp [hne]
    rw [hmul]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]
    ring
  have hlag1 : dotC ax (z 1 - z 3) ^ 2 + wedgeC ax (z 1 - z 3) ^ 2 = distEdge z 4 ^ 2 := by
    have hl : dotC ax (z 1 - z 3) ^ 2 + wedgeC ax (z 1 - z 3) ^ 2 =
        ‖ax‖ ^ 2 * ‖z 1 - z 3‖ ^ 2 := by
      simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]; ring
    rw [hl, hax_norm2, one_mul, ← hd4]
  have hlag3 : dotC ax (z 2 - z 3) ^ 2 + wedgeC ax (z 2 - z 3) ^ 2 = distEdge z 5 ^ 2 := by
    have hl : dotC ax (z 2 - z 3) ^ 2 + wedgeC ax (z 2 - z 3) ^ 2 =
        ‖ax‖ ^ 2 * ‖z 2 - z 3‖ ^ 2 := by
      simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]; ring
    rw [hl, hax_norm2, one_mul, ← hd5]
  have hlag13 : 2 * (dotC ax (z 1 - z 3) * dotC ax (z 2 - z 3) +
      wedgeC ax (z 1 - z 3) * wedgeC ax (z 2 - z 3)) =
      distEdge z 4 ^ 2 + distEdge z 5 ^ 2 - distEdge z 3 ^ 2 := by
    have hl : dotC ax (z 1 - z 3) * dotC ax (z 2 - z 3) +
        wedgeC ax (z 1 - z 3) * wedgeC ax (z 2 - z 3) =
        ‖ax‖ ^ 2 * dotC (z 1 - z 3) (z 2 - z 3) := by
      simp only [← dotC_self_eq_norm_sq, dotC, wedgeC]; ring
    rw [hl, hax_norm2, one_mul, hd3, hd4, hd5]
    simp only [← dotC_self_eq_norm_sq, dotC, Complex.sub_re, Complex.sub_im]
    ring
  have hcoord : ∀ k ∈ nonWedgeFinset11,
      MvPolynomial.aeval (distVec z) (clearedShapeCoord k) = M * jetShapeVecC z k := by
    intro k hk
    fin_cases k <;> simp [nonWedgeFinset11] at hk
    · -- k = 0
      dsimp only [clearedShapeCoord, jetShapeVecC, M]
      rw [map_mul, MvPolynomial.aeval_X]
      dsimp only [distVec]
      rw [hd2]
    · -- k = 1
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_sub, map_add, map_pow, map_pow, map_pow,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have hdot1_c : (distVec z 2) ^ 2 + (distVec z 4) ^ 2 - (distVec z 0) ^ 2 =
          2 * distVec z 2 * (dotC ax (z 1 - z 3) : ℂ) := by
        dsimp only [distVec]
        exact_mod_cast hdot1.symm
      rw [hdot1_c, hM_eq, ← hskip 2]
      dsimp only [ax]; ring
    · -- k = 3
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_sub, map_add, map_pow, map_pow, map_pow,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      have hdot3_c : (distVec z 2) ^ 2 + (distVec z 5) ^ 2 - (distVec z 1) ^ 2 =
          2 * distVec z 2 * (dotC ax (z 2 - z 3) : ℂ) := by
        dsimp only [distVec]
        exact_mod_cast hdot3.symm
      rw [hdot3_c, hM_eq, ← hskip 2]
      dsimp only [ax]; ring
    · -- k = 5 (e = 0)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 0]
      have hinv : ((‖z 1 - z 0‖)⁻¹ : ℂ) = (distVec z 0)⁻¹ := by
        dsimp [distVec]; rw [hd0]
      rw [hinv]; field_simp [hr_ne 0]
    · -- k = 6 (e = 1)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 1]
      have hinv : ((‖z 2 - z 0‖)⁻¹ : ℂ) = (distVec z 1)⁻¹ := by
        dsimp [distVec]; rw [hd1]
      rw [hinv]; field_simp [hr_ne 1]
    · -- k = 7 (e = 2)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 2]
      have hinv : ((‖z 3 - z 0‖)⁻¹ : ℂ) = (distVec z 2)⁻¹ := by
        dsimp [distVec]; rw [norm_sub_rev (z 3) (z 0), hd2]
      rw [hinv]; field_simp [hr_ne 2]
    · -- k = 8 (e = 3)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 3]
      have hinv : ((‖z 2 - z 1‖)⁻¹ : ℂ) = (distVec z 3)⁻¹ := by
        dsimp [distVec]; rw [hd3]
      rw [hinv]; field_simp [hr_ne 3]
    · -- k = 9 (e = 4)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 4]
      have hinv : ((‖z 3 - z 1‖)⁻¹ : ℂ) = (distVec z 4)⁻¹ := by
        dsimp [distVec]; rw [norm_sub_rev (z 3) (z 1), hd4]
      rw [hinv]; field_simp [hr_ne 4]
    · -- k = 10 (e = 5)
      dsimp only [clearedShapeCoord, jetShapeVecC]
      rw [map_mul, map_ofNat, hM_eq, ← hskip 5]
      have hinv : ((‖z 3 - z 2‖)⁻¹ : ℂ) = (distVec z 5)⁻¹ := by
        dsimp [distVec]; rw [norm_sub_rev (z 3) (z 2), hd5]
      rw [hinv]; field_simp [hr_ne 5]
  refine ⟨hM_ne, hcoord, ?_, ?_, ?_⟩
  · -- clearedWedge22
    unfold clearedWedge22
    rw [map_sub, map_pow, map_pow, map_mul, MvPolynomial.aeval_X,
        hcoord 1 (by decide)]
    change (M * distVec z 4) ^ 2 - (M * jetShapeVecC z 1) ^ 2 = (M * jetShapeVecC z 2) ^ 2
    have hlag1_c : (jetShapeVecC z 1) ^ 2 + (jetShapeVecC z 2) ^ 2 = (distVec z 4) ^ 2 := by
      dsimp only [jetShapeVecC, distVec, ax] at hlag1 ⊢
      exact_mod_cast hlag1
    linear_combination -(M ^ 2) * hlag1_c
  · -- clearedWedge44
    unfold clearedWedge44
    rw [map_sub, map_pow, map_pow, map_mul, MvPolynomial.aeval_X,
        hcoord 3 (by decide)]
    change (M * distVec z 5) ^ 2 - (M * jetShapeVecC z 3) ^ 2 = (M * jetShapeVecC z 4) ^ 2
    have hlag3_c : (jetShapeVecC z 3) ^ 2 + (jetShapeVecC z 4) ^ 2 = (distVec z 5) ^ 2 := by
      dsimp only [jetShapeVecC, distVec, ax] at hlag3 ⊢
      exact_mod_cast hlag3
    linear_combination -(M ^ 2) * hlag3_c
  · -- clearedWedge24
    unfold clearedWedge24
    rw [map_sub, map_mul, map_mul, map_mul, map_prod, map_sub, map_add,
        map_pow, map_pow, map_pow,
        hcoord 1 (by decide), hcoord 3 (by decide)]
    simp only [MvPolynomial.aeval_X]
    change M * (∏ e : Fin 6, distVec z e) *
        (distVec z 4 ^ 2 + distVec z 5 ^ 2 - distVec z 3 ^ 2) -
        (M * jetShapeVecC z 1) * (M * jetShapeVecC z 3) =
      (M * jetShapeVecC z 2) * (M * jetShapeVecC z 4)
    have hlag13_c : 2 * (jetShapeVecC z 1 * jetShapeVecC z 3 +
        jetShapeVecC z 2 * jetShapeVecC z 4) =
        distVec z 4 ^ 2 + distVec z 5 ^ 2 - distVec z 3 ^ 2 := by
      dsimp only [jetShapeVecC, distVec, ax] at hlag13 ⊢
      exact_mod_cast hlag13
    rw [← hlag13_c]
    have h2prod : 2 * (∏ e : Fin 6, distVec z e) = M := hM_eq.symm
    linear_combination M * (jetShapeVecC z 1 * jetShapeVecC z 3 +
      jetShapeVecC z 2 * jetShapeVecC z 4) * h2prod

private lemma aeval_distVec_clearOrientationSymPoly
    {P : JetShapeRing} (hfix : mirrorShapeAlgHom P = P)
    {z : Fin 4 → ℂ} (hcoll : Function.Injective z) :
    let D : ℕ := P.support.sup Finsupp.degree
    MvPolynomial.aeval (distVec z) (clearOrientationSymPoly P) =
      (MvPolynomial.aeval (distVec z) distProd6) ^ D *
        MvPolynomial.aeval (jetShapeVecC z) P := by
  obtain ⟨_, hcoord, hw22, hw44, hw24⟩ := aeval_distVec_clearedShape hcoll
  let M : ℂ := MvPolynomial.aeval (distVec z) distProd6
  let D : ℕ := P.support.sup Finsupp.degree
  change MvPolynomial.aeval (distVec z) (clearOrientationSymPoly P) =
    M ^ D * MvPolynomial.aeval (jetShapeVecC z) P
  unfold clearOrientationSymPoly
  dsimp only
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg_le : α.degree ≤ D := Finset.le_sup hα
  have hpar : (α 2 + α 4) % 2 = 0 := support_parity_of_mirrorShape_fixed hfix hα
  rw [map_mul, MvPolynomial.aeval_C]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  suffices hmon : MvPolynomial.aeval (distVec z) (clearedShapeMonomial D α) =
      M ^ D * ∏ k : Fin 11, jetShapeVecC z k ^ α k by
    rw [hmon]; ring
  unfold clearedShapeMonomial
  rw [map_mul, map_mul, map_pow, map_prod, map_mul, map_mul, map_pow, map_pow,
      hw22, hw44]
  have hprod_non : (∏ k ∈ nonWedgeFinset11,
        MvPolynomial.aeval (distVec z) (clearedShapeCoord k ^ α k)) =
      M ^ (∑ k ∈ nonWedgeFinset11, α k) *
        ∏ k ∈ nonWedgeFinset11, jetShapeVecC z k ^ α k := by
    have ht : ∀ k ∈ nonWedgeFinset11,
        MvPolynomial.aeval (distVec z) (clearedShapeCoord k ^ α k) =
          M ^ α k * jetShapeVecC z k ^ α k := by
      intro k hk
      rw [map_pow, hcoord k hk, mul_pow]
    rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_non]
  have hw_part : ((M * jetShapeVecC z 2) ^ 2) ^ (α 2 / 2) *
        ((M * jetShapeVecC z 4) ^ 2) ^ (α 4 / 2) *
        MvPolynomial.aeval (distVec z) (if α 2 % 2 = 1 then clearedWedge24 else 1) =
      M ^ (α 2 + α 4) * (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4) := by
    by_cases h2odd : α 2 % 2 = 1
    · have h4odd : α 4 % 2 = 1 := by omega
      have h2_eq : 2 * (α 2 / 2) + 1 = α 2 := by omega
      have h4_eq : 2 * (α 4 / 2) + 1 = α 4 := by omega
      simp only [h2odd, ↓reduceIte, hw24]
      calc ((M * jetShapeVecC z 2) ^ 2) ^ (α 2 / 2) *
              ((M * jetShapeVecC z 4) ^ 2) ^ (α 4 / 2) *
              (M * jetShapeVecC z 2 * (M * jetShapeVecC z 4))
          = ((M * jetShapeVecC z 2) ^ (2 * (α 2 / 2)) * (M * jetShapeVecC z 2)) *
              ((M * jetShapeVecC z 4) ^ (2 * (α 4 / 2)) * (M * jetShapeVecC z 4)) := by
              simp only [← pow_mul]; ring
        _ = (M * jetShapeVecC z 2) ^ α 2 * (M * jetShapeVecC z 4) ^ α 4 := by
              rw [← pow_succ, ← pow_succ, h2_eq, h4_eq]
        _ = M ^ (α 2 + α 4) * (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4) := by
              rw [mul_pow, mul_pow, pow_add]; ring
    · have h2even : α 2 % 2 = 0 := by omega
      have h4even : α 4 % 2 = 0 := by omega
      have h2_eq : 2 * (α 2 / 2) = α 2 := by omega
      have h4_eq : 2 * (α 4 / 2) = α 4 := by omega
      simp only [h2odd, ↓reduceIte, map_one, mul_one]
      calc ((M * jetShapeVecC z 2) ^ 2) ^ (α 2 / 2) *
              ((M * jetShapeVecC z 4) ^ 2) ^ (α 4 / 2)
          = (M * jetShapeVecC z 2) ^ α 2 * (M * jetShapeVecC z 4) ^ α 4 := by
              rw [← pow_mul, ← pow_mul, h2_eq, h4_eq]
        _ = M ^ (α 2 + α 4) * (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4) := by
              rw [mul_pow, mul_pow, pow_add]; ring
  rw [hw_part]
  have hdeg_split : (∑ k ∈ nonWedgeFinset11, α k) + (α 2 + α 4) = α.degree := by
    have hdeg_all : α.degree = ∑ k : Fin 11, α k := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      simp [Finsupp.sum_fintype]
    rw [hdeg_all]
    dsimp only [nonWedgeFinset11]
    simp [Fin.sum_univ_succ]
    omega
  have hprod_all : (∏ k ∈ nonWedgeFinset11, jetShapeVecC z k ^ α k) *
      (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4) =
      ∏ k : Fin 11, jetShapeVecC z k ^ α k := by
    dsimp only [nonWedgeFinset11]
    simp [Fin.prod_univ_succ]
    ring
  have hM_pow : M ^ (D - α.degree) * M ^ (∑ k ∈ nonWedgeFinset11, α k) * M ^ (α 2 + α 4) =
      M ^ D := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc M ^ (D - α.degree) *
          (M ^ (∑ k ∈ nonWedgeFinset11, α k) * ∏ k ∈ nonWedgeFinset11, jetShapeVecC z k ^ α k) *
          (M ^ (α 2 + α 4) * (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4))
      = (M ^ (D - α.degree) * M ^ (∑ k ∈ nonWedgeFinset11, α k) * M ^ (α 2 + α 4)) *
          ((∏ k ∈ nonWedgeFinset11, jetShapeVecC z k ^ α k) *
            (jetShapeVecC z 2 ^ α 2 * jetShapeVecC z 4 ^ α 4)) := by ring
    _ = M ^ D * ∏ k : Fin 11, jetShapeVecC z k ^ α k := by rw [hM_pow, hprod_all]

/-- **Distance-Ideal Separation at Every Nonsquare Rectangle (`0 sorry`):**
For every centered unit-inertia unit-mass `Fin 4` Newtonian trajectory `(z, w)` on `(a, b)` and
every nonsquare rectangle `unitRectConfig u` (`u ∈ Ioo (0 : ℝ) 1`, `u ^ 2 + 2 * u - 1 ≠ 0`),
there exists `P_dist ∈ distVanishingIdeal a b z` (`⊂ ℂ[r_0, ..., r_5]`) such that
`MvPolynomial.aeval (distVec (unitRectConfig u)) P_dist ≠ 0`. -/
theorem exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hnsq : u ^ 2 + 2 * u - 1 ≠ 0) :
    ∃ P_dist : MvPolynomial (Fin 6) ℂ,
      P_dist ∈ distVanishingIdeal a b z ∧
      MvPolynomial.aeval (distVec (unitRectConfig u)) P_dist ≠ 0 := by
  let ev_star : JetShapeRing →ₐ[ℂ] ℂ := MvPolynomial.aeval (jetShapeVecC (unitRectConfig u))
  obtain ⟨Δ₁, hΔ₁_star, hΔ₁_kill⟩ :=
    projective_nullstellensatz_minor_elimination
      rectHomogDeg rectHomogSys rectHomogSys_isHomogeneous ev_star
      (no_projective_velocity_at_nonsquare_unitRect hu hnsq)
  -- Vanishing of `Δ₁` along `(z, w)` and along the conjugated trajectory `(z_bar, w_bar)`:
  have hΔ₁_traj : ∀ t ∈ Ioo a b, MvPolynomial.aeval (jetShapeVecC (z t)) Δ₁ = 0 := by
    intro t ht
    obtain ⟨hv_ne, hv_sys⟩ := aeval_rectHomogSys_on_trajectory hSol hcent hI ht
    exact hΔ₁_kill (MvPolynomial.aeval (jetShapeVecC (z t))) (jetVelVecC (z t) (w t)) hv_ne hv_sys
  let z_bar : ℝ → Fin 4 → ℂ := fun t i => starRingEnd ℂ (z t i)
  let w_bar : ℝ → Fin 4 → ℂ := fun t i => starRingEnd ℂ (w t i)
  have hSol_bar : IsNewtonianSolutionC 1 m4 a b z_bar w_bar := star_isNewtonianSolutionC hSol
  have hcent_bar : ∀ t : ℝ, centerOfMassC m4 (z_bar t) = 0 :=
    fun t => star_centerOfMassC_zero (hcent t)
  have hI_bar : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z_bar t) = 1 :=
    fun t ht => (star_momentOfInertiaC_eq (hcent t)).trans (hI t ht)
  have hΔ₁_mirror_traj : ∀ t ∈ Ioo a b,
      MvPolynomial.aeval (jetShapeVecC (z t)) (mirrorShapeAlgHom Δ₁) = 0 := by
    intro t ht
    rw [aeval_mirrorShapeAlgHom, ← jetShapeVecC_star (z t)]
    obtain ⟨hv_ne, hv_sys⟩ := aeval_rectHomogSys_on_trajectory hSol_bar hcent_bar hI_bar ht
    exact hΔ₁_kill (MvPolynomial.aeval (jetShapeVecC (z_bar t)))
      (jetVelVecC (z_bar t) (w_bar t)) hv_ne hv_sys
  -- Symmetrize `Δ₁` under `mirrorShapeAlgHom`:
  let Δ_sym : JetShapeRing :=
    if ev_star (mirrorShapeAlgHom Δ₁) = 0 then
      Δ₁ + mirrorShapeAlgHom Δ₁
    else
      Δ₁ * mirrorShapeAlgHom Δ₁
  have hΔ_fix : mirrorShapeAlgHom Δ_sym = Δ_sym := by
    dsimp only [Δ_sym]
    split_ifs
    · rw [map_add, mirrorShapeAlgHom_involutive, add_comm]
    · rw [map_mul, mirrorShapeAlgHom_involutive, mul_comm]
  have hΔ_traj : ∀ t ∈ Ioo a b, MvPolynomial.aeval (jetShapeVecC (z t)) Δ_sym = 0 := by
    intro t ht
    dsimp only [Δ_sym]
    split_ifs
    · rw [map_add, hΔ₁_traj t ht, hΔ₁_mirror_traj t ht, add_zero]
    · rw [map_mul, hΔ₁_traj t ht, zero_mul]
  have hΔ_star_ne : ev_star Δ_sym ≠ 0 := by
    dsimp only [Δ_sym]
    split_ifs with hm0
    · rw [map_add, hΔ₁_star, hm0, add_zero]; exact one_ne_zero
    · rw [map_mul, hΔ₁_star, one_mul]; exact hm0
  -- Clear denominators into `MvPolynomial (Fin 6) ℂ`:
  let P_dist : MvPolynomial (Fin 6) ℂ := clearOrientationSymPoly Δ_sym
  refine ⟨P_dist, ?_, ?_⟩
  · rw [distVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [Function.comp_apply, P_dist]
    rw [aeval_distVec_clearOrientationSymPoly hΔ_fix (hSol.collisionFree t ht),
        hΔ_traj t ht, mul_zero]
  · dsimp only [P_dist]
    obtain ⟨hinj_rect, _, _, _⟩ := unitRectConfig_properties hu
    obtain ⟨hM_rect_ne, _, _, _, _⟩ := aeval_distVec_clearedShape hinj_rect
    rw [aeval_distVec_clearOrientationSymPoly hΔ_fix hinj_rect]
    exact mul_ne_zero (pow_ne_zero _ hM_rect_ne) hΔ_star_ne

end Saari.EqualMass
