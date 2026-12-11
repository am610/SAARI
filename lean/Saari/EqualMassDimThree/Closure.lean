import Saari.EqualMassDimThree.Irred
import Saari.EqualMassDimThree.RectElim
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp

/-!
# Equal-Mass `d = 3`: Unconditional Exclusion of Dimension Three (`no_dim_three`, `0 sorry`)

Combines:
1. `irreducible_gKPoly` (`Saari.EqualMassDimThree.Irred`): irreducibility of the 4-variable level-set
   hypersurface polynomial `gKPoly (4 * U0 ^ 2 : ℂ) ∈ MvPolynomial (Fin 4) ℂ` for all `4 * U0 ^ 2 ≥ 234`;
2. `exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect` (`Saari.EqualMassDimThree.RectElim`): distance-ideal
   separation at every nonsquare unit-inertia rectangle `unitRectConfig u_*`;
3. `unit_inertia_four_equal_U_ge_square`, `sqDistZariskiDim_le_zero_at_square_potential`, and
   `exists_nonsquare_unitRect_of_gt_square_potential` (`Saari.EqualMassHaar`);
4. Sign-free complex-conjugate configuration lift (`y_j = starRingEnd ℂ x_j`) + integral going-up
   Krull dimension invariance between `ℂ[s_0, ..., s_5]` and `ℂ[r_0, ..., r_5]`

to prove `Saari.EqualMass.no_dim_three` unconditionally with `0 sorry` and `0` custom axioms.
-/

open scoped BigOperators Polynomial
open Finset Set

set_option maxRecDepth 16384

namespace Saari.EqualMass

/-! ## 1. Integral Krull-Dimension Equality Along `sqMap : ℂ[s_0, ..., s_5] → ℂ[r_0, ..., r_5]` -/

noncomputable def sqDistSubstAlgHom :
    MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.aeval (fun e : Fin 6 => (MvPolynomial.X e : MvPolynomial (Fin 6) ℂ) ^ 2)

noncomputable abbrev sqDistSubstHom : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 6) ℂ :=
  sqDistSubstAlgHom.toRingHom

lemma aeval_sqDistSubstHom {R : Type*} [CommSemiring R] [Algebra ℂ R]
    (v : Fin 6 → R) (P : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial.aeval v (sqDistSubstHom P) =
      MvPolynomial.aeval (fun e => (v e) ^ 2) P := by
  have hcomp : (MvPolynomial.aeval v).comp sqDistSubstAlgHom =
      MvPolynomial.aeval (fun e => (v e) ^ 2) := by
    apply MvPolynomial.algHom_ext
    intro e
    simp [sqDistSubstAlgHom]
  exact DFunLike.congr_fun hcomp P

lemma distVanishingIdeal_comap_sqDistSubstHom (a b : ℝ) (z : ℝ → Fin 4 → ℂ) :
    (distVanishingIdeal a b z).comap sqDistSubstHom = sqDistVanishingIdeal a b z := by
  ext P
  rw [Ideal.mem_comap, distVanishingIdeal, sqDistVanishingIdeal,
      MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
  have hsq_vec : ∀ t : ℝ, (fun e : Fin 6 => (distVec (z t) e) ^ 2) = sqDistVec (z t) := by
    intro t; funext e; dsimp [distVec, sqDistVec_apply]; push_cast; rfl
  constructor
  · intro h
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [Function.comp_apply]
    rw [← hsq_vec t, ← aeval_sqDistSubstHom]
    exact h (distVec (z t)) ⟨t, ht, rfl⟩
  · intro h
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [Function.comp_apply]
    rw [aeval_sqDistSubstHom, hsq_vec t]
    exact h (sqDistVec (z t)) ⟨t, ht, rfl⟩

private lemma quotient_sqDistSubst_injective_and_isIntegral
    (J : Ideal (MvPolynomial (Fin 6) ℂ)) :
    let ψ : (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom) →+*
        (MvPolynomial (Fin 6) ℂ ⧸ J) :=
      Ideal.quotientMap J sqDistSubstHom le_rfl
    Function.Injective ψ ∧ ψ.IsIntegral := by
  intro ψ
  have hinj : Function.Injective ψ := Ideal.quotientMap_injective' le_rfl
  refine ⟨hinj, ?_⟩
  let _ : Algebra (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom)
      (MvPolynomial (Fin 6) ℂ ⧸ J) := ψ.toAlgebra
  change ∀ y : MvPolynomial (Fin 6) ℂ ⧸ J,
    IsIntegral (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom) y
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨Q, rfl⟩
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk J (MvPolynomial.C c) =
        algebraMap (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom)
          (MvPolynomial (Fin 6) ℂ ⧸ J)
          (Ideal.Quotient.mk (J.comap sqDistSubstHom) (MvPolynomial.C c)) := by
      change Ideal.Quotient.mk J (MvPolynomial.C c) =
        ψ (Ideal.Quotient.mk (J.comap sqDistSubstHom) (MvPolynomial.C c))
      rw [Ideal.quotientMap_mk]
      congr 1
      change MvPolynomial.C c = sqDistSubstAlgHom (MvPolynomial.C c)
      simp [sqDistSubstAlgHom]
    rw [hc]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p e hp =>
    rw [map_mul]
    refine hp.mul ?_
    let s_bar := Ideal.Quotient.mk (J.comap sqDistSubstHom) (MvPolynomial.X e)
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s_bar, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C s_bar (by decide : 2 ≠ 0)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      have hsq : (Ideal.Quotient.mk J (MvPolynomial.X e)) ^ 2 =
          (algebraMap (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom)
            (MvPolynomial (Fin 6) ℂ ⧸ J)) s_bar := by
        change (Ideal.Quotient.mk J (MvPolynomial.X e)) ^ 2 = ψ s_bar
        dsimp only [s_bar]
        rw [Ideal.quotientMap_mk, ← map_pow]
        congr 1
        change (MvPolynomial.X e) ^ 2 = sqDistSubstAlgHom (MvPolynomial.X e)
        simp [sqDistSubstAlgHom]
      rw [hsq, sub_self]

private lemma ringKrullDim_eq_of_injective_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf_inj : Function.Injective f) (hf_int : f.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  let _ : Algebra A B := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf_int⟩
  have hker : RingHom.ker (algebraMap A B) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (algebraMap A B)).mp hf_inj
  apply le_antisymm
  · refine iSup_le fun (l : LTSeries (PrimeSpectrum B)) => ?_
    let lA : LTSeries (PrimeSpectrum A) :=
      { length := l.length
        toFun := fun i => PrimeSpectrum.comap (algebraMap A B) (l i)
        step := fun i => Ideal.IsIntegral.under_lt_under (l.step i) }
    exact le_iSup_of_le lA le_rfl
  · refine iSup_le fun (l : LTSeries (PrimeSpectrum A)) => ?_
    let p0 : Ideal A := (RelSeries.head l).asIdeal
    have : p0.IsPrime := (RelSeries.head l).isPrime
    have hbot_le : (⊥ : Ideal B).under A ≤ p0 := by
      have h1 : (⊥ : Ideal B).under A = RingHom.ker (algebraMap A B) := by
        ext x; simp [Ideal.under, RingHom.mem_ker]
      rw [h1, hker]
      exact bot_le
    obtain ⟨P0, _, hP0_prime, hP0_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p0 (⊥ : Ideal B) hbot_le
    have : P0.IsPrime := hP0_prime
    have : P0.LiesOver (RelSeries.head l).asIdeal := ⟨hP0_under.symm⟩
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp (R := A) (S := B) l P0
    exact le_iSup_of_le L (by rw [hlen])

lemma ringKrullDim_quotient_eq_comap_sqDistSubstHom (J : Ideal (MvPolynomial (Fin 6) ℂ)) :
    ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ J) =
      ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ J.comap sqDistSubstHom) := by
  obtain ⟨hinj, hint⟩ := quotient_sqDistSubst_injective_and_isIntegral J
  exact ringKrullDim_eq_of_injective_isIntegral _ hinj hint

/-! ## 2. Common-Denominator Rational 6-Distance Map on `{gKPoly K = 0}` -/

noncomputable def gKPlus (K : ℂ) : MvPolynomial (Fin 4) ℂ :=
  gKP4 ^ 2 * gKDtrue * (MvPolynomial.C K * gKNS5 - gKNI5) +
    gKNI5 * gKNSig4 ^ 2 * gKNS5

noncomputable def gKMrho : MvPolynomial (Fin 4) ℂ :=
  2 * gKP4 * gKNI5 * gKNSig4

noncomputable def gKRhoNum (K : ℂ) : Fin 6 → MvPolynomial (Fin 4) ℂ
  | 0 => gKMrho * (4 * MvPolynomial.X 0 * MvPolynomial.X 1 *
            MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX1)
  | 1 => gKMrho * (4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
            MvPolynomial.X 2 * MvPolynomial.X 3 * gKNX2)
  | 2 => gKMrho * gKDtrue
  | 3 => gKAK K
  | 4 => gKMrho * (4 * MvPolynomial.X 0 * MvPolynomial.X 1 *
            MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX3)
  | 5 => gKMrho * (4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
            MvPolynomial.X 2 * MvPolynomial.X 3 * gKNX4)

noncomputable def gKDistNum (K : ℂ) (e : Fin 6) : MvPolynomial (Fin 4) ℂ :=
  gKPlus K * gKRhoNum K e

noncomputable def gKDistDen (U0 : ℝ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (U0 : ℂ) * gKMrho ^ 2 * gKDtrue * gKNS5

private lemma gKPlus_sq_sub_gKPoly (U0 : ℝ) :
    let K : ℂ := (4 * U0 ^ 2 : ℂ)
    gKNI5 * (gKPlus K ^ 2 - gKPoly K) =
      4 * gKDtrue * (MvPolynomial.C (U0 : ℂ) * gKMrho * gKNS5) ^ 2 := by
  intro K
  have hK : (MvPolynomial.C K : MvPolynomial (Fin 4) ℂ) = 4 * MvPolynomial.C (U0 : ℂ) ^ 2 := by
    dsimp only [K]
    simp only [map_mul, map_ofNat, map_pow]
  unfold gKPlus gKPoly gKAK gKMrho
  rw [hK]
  ring

private noncomputable def gKSqPoly : Fin 6 → MvPolynomial (Fin 4) ℂ
  | 0 => MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX1 ^ 2
  | 1 => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * gKNX2 ^ 2
  | 2 => gKDtrue
  | 3 => gKNS5
  | 4 => MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX3 ^ 2
  | 5 => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * gKNX4 ^ 2

set_option maxHeartbeats 800000 in
private lemma aeval_gKSqPoly_planarGramCleared :
    MvPolynomial.aeval gKSqPoly planarGramClearedMvPoly6 = 0 := by
  unfold planarGramClearedMvPoly6
  simp only [map_add, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X,
    gKSqPoly, gKNX1, gKNX3, gKNX2, gKNX4, gKDtrue, gKNS5]
  ring

/-! ## 3. Sign-Free Real Configuration Lift (`y_j = starRingEnd ℂ x_j`) -/

private lemma exists_root_quad_w {w : ℂ} (_hw0 : w ≠ 0) (_hw1 : w ≠ 1) :
    ∃ x : ℂ,
      (x ^ 2 - 1) ^ 2 = -4 * w * x ^ 2 ∧
      x ≠ 0 ∧
      (x ^ 2 + 1) * (starRingEnd ℂ x ^ 2 + 1) = ((4 * ‖w - 1‖ * ‖x‖ ^ 2 : ℝ) : ℂ) ∧
      (x ^ 2 - 1) * (starRingEnd ℂ x ^ 2 - 1) = ((4 * ‖w‖ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
  let P : Polynomial ℂ := (Polynomial.X ^ 2 - 1) ^ 2 + Polynomial.C (4 * w) * Polynomial.X ^ 2
  have hP_deg : P.degree ≠ 0 := by
    have hc4 : P.coeff 4 = 1 := by
      dsimp only [P]
      have h1 : ((Polynomial.X : Polynomial ℂ) ^ 2 - 1) ^ 2 =
          Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + 1 := by
        simp only [map_ofNat]; ring
      rw [h1]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
      norm_num
    have hge : 4 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc4]; exact one_ne_zero)
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root P hP_deg
  have hx_eq : (x ^ 2 - 1) ^ 2 + 4 * w * x ^ 2 = 0 := by
    simpa [P, Polynomial.IsRoot] using hx_root
  have hxm1_sq : (x ^ 2 - 1) ^ 2 = -4 * w * x ^ 2 := by linear_combination hx_eq
  have hx_ne : x ≠ 0 := by
    rintro rfl
    norm_num at hxm1_sq
  have hxp1_sq : (x ^ 2 + 1) ^ 2 = 4 * (1 - w) * x ^ 2 := by
    linear_combination hxm1_sq
  have hnorm_prod : ∀ (u : ℂ), u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_eq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 = b ^ 2 → a = b :=
    fun ha hb hsq => (sq_eq_sq₀ ha hb).mp hsq
  have h_minus : (x ^ 2 - 1) * (starRingEnd ℂ x ^ 2 - 1) = ((4 * ‖w‖ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (x ^ 2 - 1) = starRingEnd ℂ x ^ 2 - 1 := by simp
    rw [← hconj, hnorm_prod (x ^ 2 - 1)]
    congr 1
    refine hnorm_eq (sq_nonneg _) (by positivity) ?_
    have hnorm4 : ‖(x ^ 2 - 1) ^ 2‖ = ‖-4 * w * x ^ 2‖ := congrArg (‖·‖) hxm1_sq
    simp only [norm_pow, norm_mul, norm_neg, Complex.norm_ofNat] at hnorm4
    nlinarith
  have h_plus : (x ^ 2 + 1) * (starRingEnd ℂ x ^ 2 + 1) = ((4 * ‖w - 1‖ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ (x ^ 2 + 1) = starRingEnd ℂ x ^ 2 + 1 := by simp
    rw [← hconj, hnorm_prod (x ^ 2 + 1)]
    congr 1
    refine hnorm_eq (sq_nonneg _) (by positivity) ?_
    have hnorm4 : ‖(x ^ 2 + 1) ^ 2‖ = ‖4 * (1 - w) * x ^ 2‖ := congrArg (‖·‖) hxp1_sq
    simp only [norm_pow, norm_mul, Complex.norm_ofNat, norm_sub_rev 1 w] at hnorm4
    nlinarith
  exact ⟨x, hxm1_sq, hx_ne, h_plus, h_minus⟩

/-- **Sign-Free Real Configuration Lift (`0 sorry`):**
Every centered, unit-inertia, collision-free configuration `z : Fin 4 → ℂ` with
`potentialEnergyC 1 m4 z = U0` (`0 < U0`) admits a lift `v : Fin 4 → ℂ` (`v 1 = conj (v 0)`,
`v 3 = conj (v 2)`) on `{gKPoly (4 * U0 ^ 2) = 0}` with nonzero denominator `gKDistDen U0`
and `gKDistNum (4 * U0 ^ 2) e / gKDistDen U0 = distVec z e` for all `e : Fin 6`! -/
lemma exists_gKLift_of_unit4_config {U0 : ℝ} (hU0_pos : 0 < U0)
    {z : Fin 4 → ℂ} (hcoll : Function.Injective z)
    (hcent : centerOfMassC m4 z = 0)
    (hI : momentOfInertiaC m4 z = 1)
    (hU : potentialEnergyC 1 m4 z = U0) :
    let K : ℂ := (4 * U0 ^ 2 : ℂ)
    ∃ v : Fin 4 → ℂ,
      MvPolynomial.aeval v (gKPoly K) = 0 ∧
      MvPolynomial.aeval v (gKDistDen U0) ≠ 0 ∧
      (∀ i : Fin 4, v i ≠ 0) ∧
      MvPolynomial.aeval v gKNX1 ≠ 0 ∧
      MvPolynomial.aeval v gKNX3 ≠ 0 ∧
      MvPolynomial.aeval v gKNX2 ≠ 0 ∧
      MvPolynomial.aeval v gKNX4 ≠ 0 ∧
      MvPolynomial.aeval v gKDtrue ≠ 0 ∧
      MvPolynomial.aeval v gKNS5 ≠ 0 ∧
      MvPolynomial.aeval v gKNI5 ≠ 0 ∧
      MvPolynomial.aeval v gKP4 ≠ 0 ∧
      MvPolynomial.aeval v gKNSig4 ≠ 0 ∧
      MvPolynomial.aeval v (gKAK K) ≠ 0 ∧
      (∀ e : Fin 6,
        MvPolynomial.aeval v (gKDistNum K e) / MvPolynomial.aeval v (gKDistDen U0) =
          distVec z e) := by
  intro K
  have hd_pos : ∀ e : Fin 6, 0 < distEdge z e := fun e =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hcoll.ne (sqDistPair_fst_ne_snd e).symm))
  have hz03 : z 0 - z 3 ≠ 0 := sub_ne_zero.mpr (hcoll.ne (by decide))
  let w1 : ℂ := (z 1 - z 3) / (z 0 - z 3)
  let w2 : ℂ := (z 2 - z 3) / (z 0 - z 3)
  have hw1_0 : w1 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hcoll.ne (by decide))) hz03
  have hw2_0 : w2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hcoll.ne (by decide))) hz03
  have hw1_m1_eq : w1 - 1 = (z 1 - z 0) / (z 0 - z 3) := by
    dsimp only [w1]; rw [div_sub_one hz03]; congr 1; ring
  have hw2_m1_eq : w2 - 1 = (z 2 - z 0) / (z 0 - z 3) := by
    dsimp only [w2]; rw [div_sub_one hz03]; congr 1; ring
  have hw12_eq : w2 - w1 = (z 2 - z 1) / (z 0 - z 3) := by
    dsimp only [w1, w2]; rw [← sub_div]; congr 1; ring
  have hw1_1 : w1 ≠ 1 := sub_ne_zero.mp (by
    rw [hw1_m1_eq]; exact div_ne_zero (sub_ne_zero.mpr (hcoll.ne (by decide))) hz03)
  have hw2_1 : w2 ≠ 1 := sub_ne_zero.mp (by
    rw [hw2_m1_eq]; exact div_ne_zero (sub_ne_zero.mpr (hcoll.ne (by decide))) hz03)
  obtain ⟨vx1, hvx1_sq, hvx1_ne, hvx1_p, hvx1_m⟩ := exists_root_quad_w hw1_0 hw1_1
  obtain ⟨vx2, hvx2_sq, hvx2_ne, hvx2_p, hvx2_m⟩ := exists_root_quad_w hw2_0 hw2_1
  let vy1 : ℂ := starRingEnd ℂ vx1
  let vy2 : ℂ := starRingEnd ℂ vx2
  let v : Fin 4 → ℂ
    | 0 => vx1
    | 1 => vy1
    | 2 => vx2
    | 3 => vy2
  have hv_ne : ∀ i : Fin 4, v i ≠ 0 := by
    intro i; fin_cases i
    · exact hvx1_ne
    · exact map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hvx1_ne
    · exact hvx2_ne
    · exact map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hvx2_ne
  have hxy1 : vx1 * vy1 = ((‖vx1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [vy1]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hxy2 : vx2 * vy2 = ((‖vx2‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [vy2]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let n1 : ℝ := ‖vx1‖ ^ 2
  let n2 : ℝ := ‖vx2‖ ^ 2
  have hn1_pos : 0 < n1 := sq_pos_of_pos (norm_pos_iff.mpr hvx1_ne)
  have hn2_pos : 0 < n2 := sq_pos_of_pos (norm_pos_iff.mpr hvx2_ne)
  let d : Fin 6 → ℝ := distEdge z
  have hd2_eq : d 2 = ‖z 0 - z 3‖ := by
    dsimp only [d, distEdge, sqDistPair, Matrix.cons_val]; exact norm_sub_rev _ _
  have hnw1 : ‖w1‖ = d 4 / d 2 := by
    dsimp only [w1, d, distEdge, sqDistPair, Matrix.cons_val]
    rw [norm_div, norm_sub_rev (z 3) (z 1), norm_sub_rev (z 3) (z 0)]
  have hnw2 : ‖w2‖ = d 5 / d 2 := by
    dsimp only [w2, d, distEdge, sqDistPair, Matrix.cons_val]
    rw [norm_div, norm_sub_rev (z 3) (z 2), norm_sub_rev (z 3) (z 0)]
  have hnw1m1 : ‖w1 - 1‖ = d 0 / d 2 := by
    rw [hw1_m1_eq, norm_div, hd2_eq]; rfl
  have hnw2m1 : ‖w2 - 1‖ = d 1 / d 2 := by
    rw [hw2_m1_eq, norm_div, hd2_eq]; rfl
  have hnw12 : ‖w1 - w2‖ = d 3 / d 2 := by
    rw [norm_sub_rev, hw12_eq, norm_div, hd2_eq]; rfl
  -- Evaluate all polynomial building blocks at `v` as strictly positive real numbers!
  let rD : ℝ := 16 * n1 ^ 2 * n2 ^ 2
  let rNX1 : ℝ := 4 * (d 0 / d 2) * n1
  let rNX3 : ℝ := 4 * (d 4 / d 2) * n1
  let rNX2 : ℝ := 4 * (d 1 / d 2) * n2
  let rNX4 : ℝ := 4 * (d 5 / d 2) * n2
  let rNS5 : ℝ := rD * (d 3 / d 2) ^ 2
  let rNI5 : ℝ := 4 * rD / (d 2) ^ 2
  let rP4 : ℝ := rNX1 * rNX3 * rNX2 * rNX4
  let rNSig4 : ℝ := rP4 * d 2 * (U0 - 1 / d 3)
  let rAK : ℝ := 2 * rP4 * rD * rNI5 * rNSig4 * (d 3 / d 2)
  have hev_NX1 : MvPolynomial.aeval v gKNX1 = (rNX1 : ℂ) := by
    unfold gKNX1
    simp only [map_mul, map_add, map_pow, map_one, MvPolynomial.aeval_X]
    dsimp only [v, vy1, rNX1, n1]
    rw [hvx1_p, hnw1m1]
  have hev_NX3 : MvPolynomial.aeval v gKNX3 = (rNX3 : ℂ) := by
    unfold gKNX3
    simp only [map_mul, map_sub, map_pow, map_one, MvPolynomial.aeval_X]
    dsimp only [v, vy1, rNX3, n1]
    rw [hvx1_m, hnw1]
  have hev_NX2 : MvPolynomial.aeval v gKNX2 = (rNX2 : ℂ) := by
    unfold gKNX2
    simp only [map_mul, map_add, map_pow, map_one, MvPolynomial.aeval_X]
    dsimp only [v, vy2, rNX2, n2]
    rw [hvx2_p, hnw2m1]
  have hev_NX4 : MvPolynomial.aeval v gKNX4 = (rNX4 : ℂ) := by
    unfold gKNX4
    simp only [map_mul, map_sub, map_pow, map_one, MvPolynomial.aeval_X]
    dsimp only [v, vy2, rNX4, n2]
    rw [hvx2_m, hnw2]
  have hev_D : MvPolynomial.aeval v gKDtrue = (rD : ℂ) := by
    unfold gKDtrue
    simp only [map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X]
    dsimp only [v, rD]
    calc 16 * vx1 ^ 2 * vy1 ^ 2 * vx2 ^ 2 * vy2 ^ 2
        = 16 * (vx1 * vy1) ^ 2 * (vx2 * vy2) ^ 2 := by ring
      _ = ((16 * n1 ^ 2 * n2 ^ 2 : ℝ) : ℂ) := by
          rw [hxy1, hxy2]; dsimp only [n1, n2]; push_cast; ring
  have hev_NS5 : MvPolynomial.aeval v gKNS5 = (rNS5 : ℂ) := by
    unfold gKNS5
    simp only [map_mul, map_sub, map_pow, map_one, MvPolynomial.aeval_X]
    dsimp only [v]
    have hdiff_x : (vx2 ^ 2 - vx1 ^ 2) * (vx1 ^ 2 * vx2 ^ 2 - 1) =
        4 * (w1 - w2) * vx1 ^ 2 * vx2 ^ 2 := by
      linear_combination -vx2 ^ 2 * hvx1_sq + vx1 ^ 2 * hvx2_sq
    have hdiff_y : (vy2 ^ 2 - vy1 ^ 2) * (vy1 ^ 2 * vy2 ^ 2 - 1) =
        starRingEnd ℂ ((vx2 ^ 2 - vx1 ^ 2) * (vx1 ^ 2 * vx2 ^ 2 - 1)) := by
      dsimp only [vy1, vy2]; simp
    have hww : (w1 - w2) * starRingEnd ℂ (w1 - w2) = ((‖w1 - w2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (vx2 ^ 2 - vx1 ^ 2) * (vx1 ^ 2 * vx2 ^ 2 - 1) * (vy2 ^ 2 - vy1 ^ 2) * (vy1 ^ 2 * vy2 ^ 2 - 1)
        = ((vx2 ^ 2 - vx1 ^ 2) * (vx1 ^ 2 * vx2 ^ 2 - 1)) *
            starRingEnd ℂ ((vx2 ^ 2 - vx1 ^ 2) * (vx1 ^ 2 * vx2 ^ 2 - 1)) := by
            rw [← hdiff_y]; ring
      _ = (4 * (w1 - w2) * vx1 ^ 2 * vx2 ^ 2) *
            (4 * starRingEnd ℂ (w1 - w2) * vy1 ^ 2 * vy2 ^ 2) := by
            rw [hdiff_x]
            dsimp only [vy1, vy2]
            simp only [map_mul, map_pow, map_ofNat]
      _ = 16 * ((w1 - w2) * starRingEnd ℂ (w1 - w2)) * (vx1 * vy1) ^ 2 * (vx2 * vy2) ^ 2 := by ring
      _ = (rNS5 : ℂ) := by
            rw [hww, hxy1, hxy2, hnw12]
            dsimp only [rNS5, rD, n1, n2]
            push_cast; ring
  have hsum_d2 : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2 = 4 := by
    have h4 := unit4_sum_sqDist_eq_four_inertia hcent
    rw [hI, mul_one, Fin.sum_univ_six] at h4
    dsimp only [d]
    linarith
  have hd_ne : ∀ e : Fin 6, d e ≠ 0 := fun e => (hd_pos e).ne'
  have hev_NI5 : MvPolynomial.aeval v gKNI5 = (rNI5 : ℂ) := by
    unfold gKNI5
    rw [map_add, map_add, map_add, hev_D, hev_NS5]
    simp only [map_mul, map_add, map_pow, hev_NX1, hev_NX3, hev_NX2, hev_NX4, MvPolynomial.aeval_X]
    dsimp only [v]
    have hx1y1 : vx1 ^ 2 * vy1 ^ 2 = ((n1 ^ 2 : ℝ) : ℂ) := by
      calc vx1 ^ 2 * vy1 ^ 2 = (vx1 * vy1) ^ 2 := by ring
        _ = ((n1 ^ 2 : ℝ) : ℂ) := by rw [hxy1]; dsimp [n1]; push_cast; rfl
    have hx2y2 : vx2 ^ 2 * vy2 ^ 2 = ((n2 ^ 2 : ℝ) : ℂ) := by
      calc vx2 ^ 2 * vy2 ^ 2 = (vx2 * vy2) ^ 2 := by ring
        _ = ((n2 ^ 2 : ℝ) : ℂ) := by rw [hxy2]; dsimp [n2]; push_cast; rfl
    rw [hx1y1, hx2y2]
    suffices hr : rD + n2 ^ 2 * (rNX1 ^ 2 + rNX3 ^ 2) + n1 ^ 2 * (rNX2 ^ 2 + rNX4 ^ 2) + rNS5 = rNI5 by
      exact_mod_cast hr
    have hrNI5_eq : rNI5 = (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + d 5 ^ 2) * rD / (d 2) ^ 2 := by
      dsimp only [rNI5]; rw [← hsum_d2]
    rw [hrNI5_eq]
    dsimp only [rD, rNX1, rNX3, rNX2, rNX4, rNS5]
    have hd2 : d 2 ≠ 0 := hd_ne 2
    field_simp [hd2]
    ring
  have hev_P4 : MvPolynomial.aeval v gKP4 = (rP4 : ℂ) := by
    unfold gKP4
    rw [map_mul, map_mul, map_mul, hev_NX1, hev_NX3, hev_NX2, hev_NX4]
    dsimp only [rP4]; push_cast; rfl
  have hsum_inv : 1 / d 0 + 1 / d 1 + 1 / d 2 + 1 / d 3 + 1 / d 4 + 1 / d 5 = U0 := by
    have h := hU
    rw [unit4_potential_eq_sum_inv z, Fin.sum_univ_six] at h
    simp only [d, one_div] at h ⊢
    linarith
  have hU_gt : 0 < U0 - 1 / d 3 := by
    rw [← hsum_inv]
    have h0 := one_div_pos.mpr (hd_pos 0)
    have h1 := one_div_pos.mpr (hd_pos 1)
    have h2 := one_div_pos.mpr (hd_pos 2)
    have h4 := one_div_pos.mpr (hd_pos 4)
    have h5 := one_div_pos.mpr (hd_pos 5)
    linarith
  have hev_NSig4 : MvPolynomial.aeval v gKNSig4 = (rNSig4 : ℂ) := by
    unfold gKNSig4
    rw [map_add, map_add, hev_P4]
    simp only [map_mul, map_add, map_ofNat, hev_NX1, hev_NX3, hev_NX2, hev_NX4, MvPolynomial.aeval_X]
    dsimp only [v]
    have ht1 : 4 * vx1 * vy1 = 4 * (n1 : ℂ) := by rw [mul_assoc, hxy1]
    have ht2 : 4 * vx2 * vy2 = 4 * (n2 : ℂ) := by rw [mul_assoc, hxy2]
    rw [ht1, ht2]
    suffices hr : rP4 + 4 * n1 * (rNX1 + rNX3) * rNX2 * rNX4 +
        4 * n2 * (rNX2 + rNX4) * rNX1 * rNX3 = rNSig4 by
      exact_mod_cast hr
    dsimp only [rP4, rNSig4, rNX1, rNX3, rNX2, rNX4]
    rw [← hsum_inv]
    have h0 := hd_ne 0; have h1 := hd_ne 1; have h2 := hd_ne 2
    have h3 := hd_ne 3; have h4 := hd_ne 4; have h5 := hd_ne 5
    field_simp [h0, h1, h2, h3, h4, h5, hn1_pos.ne', hn2_pos.ne']
    ring
  have hev_AK : MvPolynomial.aeval v (gKAK K) = (rAK : ℂ) := by
    unfold gKAK
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, hev_P4, hev_D, hev_NS5,
      hev_NI5, hev_NSig4]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    dsimp only [K]
    suffices hr : rP4 ^ 2 * rD * (4 * U0 ^ 2 * rNS5 - rNI5) -
        rNI5 * rNSig4 ^ 2 * rNS5 = rAK by
      exact_mod_cast hr
    dsimp only [rAK, rNSig4, rNI5, rNS5]
    have h2 := hd_ne 2; have h3 := hd_ne 3
    field_simp [h2, h3]
    ring
  have hev_GK : MvPolynomial.aeval v (gKPoly K) = 0 := by
    unfold gKPoly
    simp only [map_sub, map_mul, map_pow, map_ofNat, hev_AK, hev_P4, hev_D, hev_NI5,
      hev_NSig4, hev_NS5]
    suffices hr : rAK ^ 2 - 4 * rP4 ^ 2 * rD * rNI5 ^ 2 * rNSig4 ^ 2 * rNS5 = 0 by
      exact_mod_cast hr
    dsimp only [rAK, rNS5]
    have h2 := hd_ne 2
    field_simp [h2]
    ring
  -- Positivity of all real components gives immediate non-vanishing!
  have hrD_pos : 0 < rD := by dsimp [rD]; positivity
  have hrNX1_pos : 0 < rNX1 := by dsimp [rNX1]; have := hd_pos 0; have := hd_pos 2; positivity
  have hrNX3_pos : 0 < rNX3 := by dsimp [rNX3]; have := hd_pos 4; have := hd_pos 2; positivity
  have hrNX2_pos : 0 < rNX2 := by dsimp [rNX2]; have := hd_pos 1; have := hd_pos 2; positivity
  have hrNX4_pos : 0 < rNX4 := by dsimp [rNX4]; have := hd_pos 5; have := hd_pos 2; positivity
  have hrNS5_pos : 0 < rNS5 := by dsimp [rNS5]; have := hd_pos 3; have := hd_pos 2; positivity
  have hrNI5_pos : 0 < rNI5 := by dsimp [rNI5]; have := hd_pos 2; positivity
  have hrP4_pos : 0 < rP4 := by dsimp [rP4]; positivity
  have hrNSig4_pos : 0 < rNSig4 := by dsimp [rNSig4]; have := hd_pos 2; positivity
  have hrAK_pos : 0 < rAK := by dsimp [rAK]; have := hd_pos 3; have := hd_pos 2; positivity
  let rMrho : ℝ := 2 * rP4 * rNI5 * rNSig4
  have hrMrho_pos : 0 < rMrho := by dsimp [rMrho]; positivity
  have hev_Mrho : MvPolynomial.aeval v gKMrho = (rMrho : ℂ) := by
    unfold gKMrho
    simp only [map_mul, map_ofNat, hev_P4, hev_NI5, hev_NSig4]
    dsimp [rMrho]; push_cast; rfl
  let rDen : ℝ := U0 * rMrho ^ 2 * rD * rNS5
  have hrDen_pos : 0 < rDen := by dsimp [rDen]; positivity
  have hev_Den : MvPolynomial.aeval v (gKDistDen U0) = (rDen : ℂ) := by
    unfold gKDistDen
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, hev_Mrho, hev_D, hev_NS5]
    dsimp [rDen]; push_cast; rfl
  have hev_Plus : MvPolynomial.aeval v (gKPlus K) =
      ((rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5 : ℝ) : ℂ) := by
    have hrel : gKPlus K = gKAK K + 2 * gKNI5 * gKNSig4 ^ 2 * gKNS5 := by
      unfold gKPlus gKAK; ring
    rw [hrel]
    simp only [map_add, map_mul, map_pow, map_ofNat, hev_AK, hev_NI5, hev_NSig4, hev_NS5]
    push_cast; ring
  have hrPlus_eq : rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5 = U0 * rMrho * rNS5 * d 2 := by
    dsimp only [rAK, rMrho, rNSig4, rNI5, rNS5]
    have h2 := hd_ne 2; have h3 := hd_ne 3
    field_simp [h2, h3]
    ring
  have hdist_all : ∀ e : Fin 6,
      MvPolynomial.aeval v (gKDistNum K e) / MvPolynomial.aeval v (gKDistDen U0) =
        distVec z e := by
    intro e
    unfold gKDistNum
    rw [map_mul, hev_Plus, hev_Den, distVec]
    have hxy1_4 : 4 * vx1 * vy1 * vx2 ^ 2 * vy2 ^ 2 = ((rD / (4 * n1) : ℝ) : ℂ) := by
      calc 4 * vx1 * vy1 * vx2 ^ 2 * vy2 ^ 2
          = 4 * (vx1 * vy1) * (vx2 * vy2) ^ 2 := by ring
        _ = ((rD / (4 * n1) : ℝ) : ℂ) := by
            rw [hxy1, hxy2]; dsimp [rD, n1, n2]
            have hn1_c : (‖vx1‖ : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hvx1_ne).ne'
            push_cast; field_simp [hn1_c]; ring
    have hxy2_4 : 4 * vx1 ^ 2 * vy1 ^ 2 * vx2 * vy2 = ((rD / (4 * n2) : ℝ) : ℂ) := by
      calc 4 * vx1 ^ 2 * vy1 ^ 2 * vx2 * vy2
          = 4 * (vx1 * vy1) ^ 2 * (vx2 * vy2) := by ring
        _ = ((rD / (4 * n2) : ℝ) : ℂ) := by
            rw [hxy1, hxy2]; dsimp [rD, n1, n2]
            have hn2_c : (‖vx2‖ : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hvx2_ne).ne'
            push_cast; field_simp [hn2_c]; ring
    fin_cases e
    · dsimp only [Fin.zero_eta, gKRhoNum]
      simp only [map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, hev_Mrho, hev_NX1]
      dsimp only [v]
      have h1 : 4 * vx1 * vy1 * vx2 ^ 2 * vy2 ^ 2 * (rNX1 : ℂ) = ((rD * (d 0 / d 2) : ℝ) : ℂ) := by
        rw [hxy1_4]; dsimp [rNX1]
        have hn1_c : (n1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1_pos.ne'
        push_cast; field_simp [hn1_c]
      rw [h1]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * (rMrho * (rD * (d 0 / d 2))) / rDen = d 0 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen]
      have h2 := hd_ne 2
      field_simp [hrDen_pos.ne', h2, hU0_pos.ne', hrMrho_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
    · dsimp only [Fin.mk_one, gKRhoNum]
      simp only [map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, hev_Mrho, hev_NX2]
      dsimp only [v]
      have h1 : 4 * vx1 ^ 2 * vy1 ^ 2 * vx2 * vy2 * (rNX2 : ℂ) = ((rD * (d 1 / d 2) : ℝ) : ℂ) := by
        rw [hxy2_4]; dsimp [rNX2]
        have hn2_c : (n2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn2_pos.ne'
        push_cast; field_simp [hn2_c]
      rw [h1]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * (rMrho * (rD * (d 1 / d 2))) / rDen = d 1 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen]
      have h2 := hd_ne 2
      field_simp [hrDen_pos.ne', h2, hU0_pos.ne', hrMrho_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
    · dsimp only [Fin.reduceFinMk, gKRhoNum]
      rw [map_mul, hev_Mrho, hev_D]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * (rMrho * rD) / rDen = d 2 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen]
      field_simp [hrDen_pos.ne', hU0_pos.ne', hrMrho_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
    · dsimp only [Fin.reduceFinMk, gKRhoNum]
      rw [hev_AK]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * rAK / rDen = d 3 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen, rAK, rMrho]
      have h2 := hd_ne 2
      field_simp [hrDen_pos.ne', h2, hU0_pos.ne', hrP4_pos.ne', hrNI5_pos.ne',
        hrNSig4_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
    · dsimp only [Fin.reduceFinMk, gKRhoNum]
      simp only [map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, hev_Mrho, hev_NX3]
      dsimp only [v]
      have h1 : 4 * vx1 * vy1 * vx2 ^ 2 * vy2 ^ 2 * (rNX3 : ℂ) = ((rD * (d 4 / d 2) : ℝ) : ℂ) := by
        rw [hxy1_4]; dsimp [rNX3]
        have hn1_c : (n1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1_pos.ne'
        push_cast; field_simp [hn1_c]
      rw [h1]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * (rMrho * (rD * (d 4 / d 2))) / rDen = d 4 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen]
      have h2 := hd_ne 2
      field_simp [hrDen_pos.ne', h2, hU0_pos.ne', hrMrho_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
    · dsimp only [Fin.reduceFinMk, gKRhoNum]
      simp only [map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, hev_Mrho, hev_NX4]
      dsimp only [v]
      have h1 : 4 * vx1 ^ 2 * vy1 ^ 2 * vx2 * vy2 * (rNX4 : ℂ) = ((rD * (d 5 / d 2) : ℝ) : ℂ) := by
        rw [hxy2_4]; dsimp [rNX4]
        have hn2_c : (n2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn2_pos.ne'
        push_cast; field_simp [hn2_c]
      rw [h1]
      suffices hr : (rAK + 2 * rNI5 * rNSig4 ^ 2 * rNS5) * (rMrho * (rD * (d 5 / d 2))) / rDen = d 5 by
        exact_mod_cast hr
      rw [hrPlus_eq]; dsimp only [rDen]
      have h2 := hd_ne 2
      field_simp [hrDen_pos.ne', h2, hU0_pos.ne', hrMrho_pos.ne', hrD_pos.ne', hrNS5_pos.ne']
  refine ⟨v, hev_GK, ?_, hv_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdist_all⟩
  · rw [hev_Den]; exact Complex.ofReal_ne_zero.mpr hrDen_pos.ne'
  · rw [hev_NX1]; exact Complex.ofReal_ne_zero.mpr hrNX1_pos.ne'
  · rw [hev_NX3]; exact Complex.ofReal_ne_zero.mpr hrNX3_pos.ne'
  · rw [hev_NX2]; exact Complex.ofReal_ne_zero.mpr hrNX2_pos.ne'
  · rw [hev_NX4]; exact Complex.ofReal_ne_zero.mpr hrNX4_pos.ne'
  · rw [hev_D]; exact Complex.ofReal_ne_zero.mpr hrD_pos.ne'
  · rw [hev_NS5]; exact Complex.ofReal_ne_zero.mpr hrNS5_pos.ne'
  · rw [hev_NI5]; exact Complex.ofReal_ne_zero.mpr hrNI5_pos.ne'
  · rw [hev_P4]; exact Complex.ofReal_ne_zero.mpr hrP4_pos.ne'
  · rw [hev_NSig4]; exact Complex.ofReal_ne_zero.mpr hrNSig4_pos.ne'
  · rw [hev_AK]; exact Complex.ofReal_ne_zero.mpr hrAK_pos.ne'

/-! ## 4. Krull Dimension Bound `ringKrullDim (ℂ[r] ⧸ 𝔮) ≤ 3` & Main Theorem `no_dim_three` -/

private lemma ringKrullDim_le_three_of_contains_level_relations
    (U0 : ℝ) (P : Ideal (MvPolynomial (Fin 6) ℂ))
    (h1 : inertiaSumMvPoly6 ∈ P)
    (h2 : -planarGramClearedMvPoly6 ∈ P)
    (h3 : potentialClearingMvPoly6 U0 ∈ P) :
    ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ P) ≤ 3 := by
  let witnessEval : Polynomial (MvPolynomial (Fin 4) ℂ) →+* ℂ :=
    Polynomial.eval₂RingHom
      (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).toRingHom 0
  have hwit_gram : witnessEval gramMonicPoly = 0 := by
    unfold gramMonicPoly gramCoeff2 gramCoeff1 gramCoeff0
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    dsimp only [witnessEval]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
    norm_num
  have hwit_comp : ∀ f : MvPolynomial (Fin 6) ℂ,
      witnessEval (hyperplaneProjHom f) = MvPolynomial.aeval collisionWitnessSq f := by
    let α1 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] ℂ :=
      { witnessEval.comp hyperplaneProjHom.toRingHom with
        commutes' c := by
          change witnessEval (hyperplaneProjHom (MvPolynomial.C c)) = c
          unfold hyperplaneProjHom
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
          change Polynomial.eval₂ (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).toRingHom 0
            (Polynomial.C _) = c
          rw [Polynomial.eval₂_C]
          exact (MvPolynomial.aeval (fun _ : Fin 4 => (3 / 4 : ℂ))).commutes c }
    have h_eq : α1 = MvPolynomial.aeval collisionWitnessSq := by
      apply MvPolynomial.algHom_ext; intro e
      have hevX : ∀ k : Fin 6,
          α1 (MvPolynomial.X k) = witnessEval (hyperplaneSubstMap k) := fun k => by
        change witnessEval (hyperplaneProjHom (MvPolynomial.X k)) = _
        unfold hyperplaneProjHom
        rw [MvPolynomial.aeval_X]
      rw [hevX e, MvPolynomial.aeval_X]
      fin_cases e <;>
        (dsimp only [witnessEval, hyperplaneSubstMap, collisionWitnessSq];
         simp; try norm_num)
    exact DFunLike.congr_fun h_eq
  let f3_bar : GramQuotRing := mkGramQuot (hyperplaneProjHom (potentialClearingMvPoly6 U0))
  have hf3_bar_ne : f3_bar ≠ 0 := by
    let ev4 : GramQuotRing →+* ℂ :=
      liftGramQuot witnessEval (fun x hx => by
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨q, rfl⟩
        rw [map_mul, hwit_gram, zero_mul])
    intro h0
    have hev0 := congrArg ev4 h0
    rw [map_zero, liftGramQuot_mk, hwit_comp] at hev0
    exact aeval_potentialClearingMvPoly6_witness_ne_zero U0 hev0
  have hdim_R3 : ringKrullDim (GramQuotRing ⧸ Ideal.span {f3_bar}) ≤ 3 := by
    have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hf3_bar_ne)
    have hle4 := hsucc.trans ringKrullDim_GramQuotRing_le_four
    revert hle4
    generalize ringKrullDim (GramQuotRing ⧸ Ideal.span {f3_bar}) = d
    intro hle4
    cases d with
    | bot => exact bot_le
    | coe x =>
      cases x with
      | top => exfalso; exact absurd hle4 (by decide)
      | coe n =>
        change (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((4 : ℕ) : ℕ∞) : WithBot ℕ∞) at hle4
        have hn : n + 1 ≤ 4 := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle4)
        change (((n : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((3 : ℕ) : ℕ∞) : WithBot ℕ∞)
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
  let mkZ : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ P) :=
    Ideal.Quotient.mkₐ ℂ P
  let invY : Fin 4 → (MvPolynomial (Fin 6) ℂ ⧸ P)
    | 0 => mkZ (MvPolynomial.X 1 + MvPolynomial.X 0)
    | 1 => mkZ (MvPolynomial.X 2 - MvPolynomial.X 0)
    | 2 => mkZ (MvPolynomial.X 3)
    | 3 => mkZ (MvPolynomial.X 4)
  let Θ_base : MvPolynomial (Fin 4) ℂ →+* (MvPolynomial (Fin 6) ℂ ⧸ P) :=
    (MvPolynomial.aeval invY).toRingHom
  let Θ0 : Polynomial (MvPolynomial (Fin 4) ℂ) →+* (MvPolynomial (Fin 6) ℂ ⧸ P) :=
    Polynomial.eval₂RingHom Θ_base (mkZ (MvPolynomial.X 0))
  have hΘ0_comp : ∀ f : MvPolynomial (Fin 6) ℂ,
      Θ0 (hyperplaneProjHom f) = mkZ f := by
    let α_comp : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ P) :=
      { Θ0.comp hyperplaneProjHom.toRingHom with
        commutes' c := by
          change Θ0 (hyperplaneProjHom (MvPolynomial.C c)) = algebraMap ℂ _ c
          unfold hyperplaneProjHom
          rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
          change Polynomial.eval₂ Θ_base (mkZ (MvPolynomial.X 0)) (Polynomial.C _) = _
          rw [Polynomial.eval₂_C]
          exact (MvPolynomial.aeval invY).commutes c }
    have h_alg : α_comp = mkZ := by
      apply MvPolynomial.algHom_ext; intro e
      have hevX : ∀ k : Fin 6,
          α_comp (MvPolynomial.X k) = Θ0 (hyperplaneSubstMap k) := fun k => by
        change Θ0 (hyperplaneProjHom (MvPolynomial.X k)) = _
        unfold hyperplaneProjHom
        rw [MvPolynomial.aeval_X]
      rw [hevX e]
      have hΘ0_X : Θ0 Polynomial.X = mkZ (MvPolynomial.X 0) :=
        Polynomial.eval₂_X Θ_base (mkZ (MvPolynomial.X 0))
      have hΘ0_CY : ∀ j : Fin 4, Θ0 (Polynomial.C (MvPolynomial.X j)) = invY j := fun j => by
        change Polynomial.eval₂ Θ_base (mkZ (MvPolynomial.X 0))
          (Polynomial.C (MvPolynomial.X j)) = invY j
        rw [Polynomial.eval₂_C]
        exact MvPolynomial.aeval_X invY j
      fin_cases e
      · dsimp [hyperplaneSubstMap]; exact hΘ0_X
      · dsimp [hyperplaneSubstMap]
        rw [map_add, map_neg, hΘ0_X, hΘ0_CY 0]; dsimp [invY]; rw [map_add]; ring
      · dsimp [hyperplaneSubstMap]
        rw [map_add, hΘ0_X, hΘ0_CY 1]; dsimp [invY]; rw [map_sub]; ring
      · dsimp [hyperplaneSubstMap]; rw [hΘ0_CY 2]
      · dsimp [hyperplaneSubstMap]; rw [hΘ0_CY 3]
      · dsimp [hyperplaneSubstMap]
        simp only [map_sub, map_ofNat, hΘ0_X, hΘ0_CY 0, hΘ0_CY 1, hΘ0_CY 2, hΘ0_CY 3]
        dsimp [invY]
        simp only [map_add, map_sub]
        have hsum0 : mkZ inertiaSumMvPoly6 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
        unfold inertiaSumMvPoly6 at hsum0
        have hc4 : MvPolynomial.C (4 : ℂ) = (4 : MvPolynomial (Fin 6) ℂ) :=
          map_ofNat MvPolynomial.C 4
        rw [hc4] at hsum0
        simp only [map_sub, Fin.sum_univ_six, map_add, map_ofNat] at hsum0
        linear_combination -hsum0
    exact DFunLike.congr_fun h_alg
  have hΘ0_gram : Θ0 gramMonicPoly = 0 := by
    rw [← hyperplaneProjHom_neg_planarGramCleared, hΘ0_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  let Θ1 : GramQuotRing →+* (MvPolynomial (Fin 6) ℂ ⧸ P) :=
    liftGramQuot Θ0 (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [map_mul, hΘ0_gram, zero_mul])
  have hΘ1_f3 : Θ1 f3_bar = 0 := by
    change liftGramQuot Θ0 _ (mkGramQuot (hyperplaneProjHom (potentialClearingMvPoly6 U0))) = 0
    rw [liftGramQuot_mk, hΘ0_comp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  let Θ2 : (GramQuotRing ⧸ Ideal.span {f3_bar}) →+* (MvPolynomial (Fin 6) ℂ ⧸ P) :=
    Ideal.Quotient.lift (Ideal.span {f3_bar}) Θ1 (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [map_mul, hΘ1_f3, zero_mul])
  have hΘ2_surj : Function.Surjective Θ2 := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
    refine ⟨Ideal.Quotient.mk (Ideal.span {f3_bar})
      (mkGramQuot (hyperplaneProjHom f)), ?_⟩
    change Θ1 (mkGramQuot (hyperplaneProjHom f)) = mkZ f
    exact hΘ0_comp f
  have hequiv := RingHom.quotientKerEquivOfSurjective hΘ2_surj
  rw [← ringKrullDim_eq_of_ringEquiv hequiv]
  exact (ringKrullDim_quotient_le (RingHom.ker Θ2)).trans hdim_R3

private noncomputable def clearDistPoly (U0 : ℝ) (Q : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  let K : ℂ := (4 * U0 ^ 2 : ℂ)
  let D : ℕ := Q.totalDegree
  ∑ α ∈ Q.support,
    MvPolynomial.C (Q.coeff α) * (gKDistDen U0) ^ (D - α.degree) *
      ∏ e : Fin 6, (gKDistNum K e) ^ (α e)

private lemma map_clearDistPoly_eq {R : Type*} [CommRing R] [Algebra ℂ R]
    (U0 : ℝ) (Q : MvPolynomial (Fin 6) ℂ)
    (ev : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] R)
    (r : Fin 6 → R)
    (hr : ∀ e : Fin 6, ev (gKDistNum (4 * U0 ^ 2 : ℂ) e) = ev (gKDistDen U0) * r e) :
    ev (clearDistPoly U0 Q) =
      (ev (gKDistDen U0)) ^ Q.totalDegree * MvPolynomial.aeval r Q := by
  unfold clearDistPoly
  dsimp only
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg_le : α.degree ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : Fin 6 →₀ ℕ => s.sum fun _ n => n) hα
  simp only [map_mul, map_pow, map_prod]
  have hprod :
      (∏ e : Fin 6, ev (gKDistNum (4 * U0 ^ 2 : ℂ) e) ^ α e) =
        (ev (gKDistDen U0)) ^ (∑ e : Fin 6, α e) * (∏ e : Fin 6, r e ^ α e) := by
    simp_rw [hr, mul_pow]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  have hsum_deg : (∑ e : Fin 6, α e) = α.degree := by
    unfold Finsupp.degree
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun e _ he =>
      Finsupp.notMem_support_iff.mp he
  have hpow_comb :
      ev (gKDistDen U0) ^ (Q.totalDegree - α.degree) * ev (gKDistDen U0) ^ α.degree =
        ev (gKDistDen U0) ^ Q.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hdeg_le]
  rw [hprod, hsum_deg]
  have hc : (algebraMap ℂ R) (Q.coeff α) = ev (MvPolynomial.C (Q.coeff α)) := by simp
  rw [← hc]
  calc (algebraMap ℂ R) (Q.coeff α) * ev (gKDistDen U0) ^ (Q.totalDegree - α.degree) *
          (ev (gKDistDen U0) ^ α.degree * ∏ e : Fin 6, r e ^ α e)
      = (ev (gKDistDen U0) ^ (Q.totalDegree - α.degree) * ev (gKDistDen U0) ^ α.degree) *
          ((algebraMap ℂ R) (Q.coeff α) * ∏ e : Fin 6, r e ^ α e) := by ring
    _ = ev (gKDistDen U0) ^ Q.totalDegree *
          ((algebraMap ℂ R) (Q.coeff α) * ∏ e : Fin 6, r e ^ α e) := by rw [hpow_comb]

set_option maxHeartbeats 3200000 in
/-- **Unconditional Dimension-Three Exclusion (`no_dim_three`, `0 sorry`):**
Same statement as the field `no_dim_three` of `EqualMassExclusions` (with `m4 = fun _ => 1`). -/
theorem no_dim_three (a b : ℝ) (z w : ℝ → Fin 4 → ℂ)
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hdim3 : sqDistZariskiDim a b z = 3) : False := by
  obtain ⟨_, U0, _, hU_const, _⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol hcent hI
  let t0 : ℝ := (a + b) / 2
  have ht0 : t0 ∈ Ioo a b := by
    have hab := hSol.hab; dsimp [t0]; constructor <;> linarith
  have hU_ge_sq : 4 * Real.sqrt 2 + 2 ≤ U0 := by
    rw [← hU_const t0 ht0]
    exact (unit_inertia_four_equal_U_ge_square (hSol.collisionFree t0 ht0) (hcent t0) (hI t0 ht0)).1
  have hU_ne_sq : U0 ≠ 4 * Real.sqrt 2 + 2 := by
    intro heq
    have hU_all : ∀ t ∈ Ioo a b, potentialEnergyC 1 m4 (z t) = 4 * Real.sqrt 2 + 2 :=
      fun t ht => (hU_const t ht).trans heq
    have hle0 := sqDistZariskiDim_le_zero_at_square_potential hSol hcent hI hU_all
    rw [hdim3] at hle0
    exact absurd hle0 (by decide)
  have hU_gt_sq : 4 * Real.sqrt 2 + 2 < U0 := lt_of_le_of_ne hU_ge_sq hU_ne_sq.symm
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hU0_pos : 0 < U0 := by linarith
  have hK_ge_234 : (234 : ℝ) ≤ 4 * U0 ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (4 * Real.sqrt 2 + 2) ^ 2 = 36 + 16 * Real.sqrt 2 := by nlinarith [hsq2]
    have h2 : (22.5 : ℝ) < 16 * Real.sqrt 2 := by
      have : (22.5 : ℝ) ^ 2 < (16 * Real.sqrt 2) ^ 2 := by nlinarith [hsq2]
      nlinarith
    nlinarith
  obtain ⟨u_star, _hu_Ioo, hu_Ioo01, hu_nsq, hu_coll, hu_cent, hu_I, hu_U⟩ :=
    exists_nonsquare_unitRect_of_gt_square_potential hU_gt_sq
  obtain ⟨P_dist, hP_mem_traj, hP_ne_rect⟩ :=
    exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect hSol hcent hI hu_Ioo01 hu_nsq.ne
  -- Construct the prime ideal `𝔮 = RingHom.ker φ` from `Irreducible (gKPoly K)`:
  let K : ℂ := (4 * U0 ^ 2 : ℂ)
  have hK_eq : K = ((4 * U0 ^ 2 : ℝ) : ℂ) := by dsimp [K]; push_cast; rfl
  have hirr_GK : Irreducible (gKPoly K) := by
    rw [hK_eq]
    exact irreducible_gKPoly hK_ge_234
  have hprime_GK : Prime (gKPoly K) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr_GK
  have : (Ideal.span {gKPoly K}).IsPrime :=
    (Ideal.span_singleton_prime hirr_GK.ne_zero).mpr hprime_GK
  let R4 := MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {gKPoly K}
  have : IsDomain R4 := Ideal.Quotient.isDomain (Ideal.span {gKPoly K})
  let L4 := FractionRing R4
  let _ : Field L4 := inferInstanceAs (Field (FractionRing R4))
  have : CharZero L4 :=
    ⟨fun m n hmn => Nat.cast_injective (R := ℂ)
      ((algebraMap ℂ L4).injective (by simpa only [map_natCast] using hmn))⟩
  let mkR4 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] R4 := Ideal.Quotient.mkₐ ℂ (Ideal.span {gKPoly K})
  let mkL4 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] L4 := (IsScalarTower.toAlgHom ℂ R4 L4).comp mkR4
  have hmkL4_GK : mkL4 (gKPoly K) = 0 := by
    change algebraMap R4 L4 (Ideal.Quotient.mk (Ideal.span {gKPoly K}) (gKPoly K)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hnot_mem_of_eval_ne : ∀ {p : MvPolynomial (Fin 4) ℂ} {v : Fin 4 → ℂ},
      MvPolynomial.aeval v (gKPoly K) = 0 → MvPolynomial.aeval v p ≠ 0 → mkL4 p ≠ 0 := by
    intro p v hv0 hvp h0
    have hR0 : Ideal.Quotient.mk (Ideal.span {gKPoly K}) p = 0 := by
      change algebraMap R4 L4 (Ideal.Quotient.mk (Ideal.span {gKPoly K}) p) = 0 at h0
      exact (IsFractionRing.injective R4 L4) (h0.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hR0
    rcases hR0 with ⟨q, rfl⟩
    rw [map_mul, hv0, zero_mul] at hvp
    exact hvp rfl
  obtain ⟨v_rect, hvR_GK, hvR_Den, hvR_X, hvR_NX1, hvR_NX3, hvR_NX2, hvR_NX4,
      hvR_D, hvR_NS5, hvR_NI5, hvR_P4, hvR_NSig4, hvR_AK, _hvR_dist⟩ :=
    exists_gKLift_of_unit4_config hU0_pos hu_coll hu_cent hu_I hu_U
  have hDen_ne : mkL4 (gKDistDen U0) ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_Den
  have hX_ne : ∀ i : Fin 4, mkL4 (MvPolynomial.X i) ≠ 0 := fun i =>
    hnot_mem_of_eval_ne hvR_GK (by simpa using hvR_X i)
  have hNX1_ne : mkL4 gKNX1 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NX1
  have hNX3_ne : mkL4 gKNX3 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NX3
  have hNX2_ne : mkL4 gKNX2 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NX2
  have hNX4_ne : mkL4 gKNX4 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NX4
  have hD_ne : mkL4 gKDtrue ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_D
  have hNS5_ne : mkL4 gKNS5 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NS5
  have hNI5_ne : mkL4 gKNI5 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NI5
  have hP4_ne : mkL4 gKP4 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_P4
  have hNSig4_ne : mkL4 gKNSig4 ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_NSig4
  have hAK_ne : mkL4 (gKAK K) ≠ 0 := hnot_mem_of_eval_ne hvR_GK hvR_AK
  have hU0_c_ne : (U0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU0_pos.ne'
  have hU0_L_ne : mkL4 (MvPolynomial.C (U0 : ℂ)) ≠ 0 := by
    rw [show mkL4 (MvPolynomial.C (U0 : ℂ)) = algebraMap ℂ L4 (U0 : ℂ) from mkL4.commutes (U0 : ℂ)]
    exact (map_ne_zero_iff (algebraMap ℂ L4) (algebraMap ℂ L4).injective).mpr hU0_c_ne
  have h2_L4_ne : (2 : L4) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ L4) 2]
    exact (map_ne_zero_iff (algebraMap ℂ L4) (algebraMap ℂ L4).injective).mpr (by norm_num)
  have hMrho_ne : mkL4 gKMrho ≠ 0 := by
    unfold gKMrho
    simp only [map_mul, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2_L4_ne hP4_ne) hNI5_ne) hNSig4_ne
  let rL : Fin 6 → L4 := fun e => mkL4 (gKDistNum K e) / mkL4 (gKDistDen U0)
  let φAlg : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] L4 := MvPolynomial.aeval rL
  let φ : MvPolynomial (Fin 6) ℂ →+* L4 := φAlg.toRingHom
  let qIdeal : Ideal (MvPolynomial (Fin 6) ℂ) := RingHom.ker φ
  have : qIdeal.IsPrime := RingHom.ker_isPrime φ
  -- Universal vanishing of `qIdeal` on `distVec z'` for ANY unit4 configuration `z'` at `U0`:
  have hq_vanish : ∀ {z' : Fin 4 → ℂ},
      Function.Injective z' → centerOfMassC m4 z' = 0 →
      momentOfInertiaC m4 z' = 1 → potentialEnergyC 1 m4 z' = U0 →
      ∀ Q ∈ qIdeal, MvPolynomial.aeval (distVec z') Q = 0 := by
    intro z' hcoll' hcent' hI' hU' Q hQ
    have hφQ : MvPolynomial.aeval rL Q = 0 := hQ
    have hrL_mul : ∀ e : Fin 6, mkL4 (gKDistNum K e) = mkL4 (gKDistDen U0) * rL e :=
      fun e => (mul_div_cancel₀ _ hDen_ne).symm
    have hclr_L4 : mkL4 (clearDistPoly U0 Q) = 0 := by
      rw [map_clearDistPoly_eq U0 Q mkL4 rL hrL_mul, hφQ, mul_zero]
    have hclr_R4 : Ideal.Quotient.mk (Ideal.span {gKPoly K}) (clearDistPoly U0 Q) = 0 := by
      change algebraMap R4 L4 (Ideal.Quotient.mk (Ideal.span {gKPoly K}) (clearDistPoly U0 Q)) = 0 at hclr_L4
      exact (IsFractionRing.injective R4 L4) (hclr_L4.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hclr_R4
    rcases hclr_R4 with ⟨C_fac, hC_fac⟩
    obtain ⟨v', hv'_GK, hv'_Den, _, _, _, _, _, _, _, _, _, _, _, hv'_dist⟩ :=
      exists_gKLift_of_unit4_config hU0_pos hcoll' hcent' hI' hU'
    have hclr_ev0 : MvPolynomial.aeval v' (clearDistPoly U0 Q) = 0 := by
      rw [hC_fac, map_mul, hv'_GK, zero_mul]
    have hr'_mul : ∀ e : Fin 6,
        MvPolynomial.aeval v' (gKDistNum K e) =
          MvPolynomial.aeval v' (gKDistDen U0) * distVec z' e := by
      intro e; rw [← hv'_dist e, mul_div_cancel₀ _ hv'_Den]
    rw [map_clearDistPoly_eq U0 Q (MvPolynomial.aeval v') (distVec z') hr'_mul] at hclr_ev0
    exact (mul_eq_zero.mp hclr_ev0).resolve_left (pow_ne_zero _ hv'_Den)
  have hq_le_traj : qIdeal ≤ distVanishingIdeal a b z := by
    intro Q hQ
    rw [distVanishingIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨t, ht, rfl⟩
    exact hq_vanish (hSol.collisionFree t ht) (hcent t) (hI t ht) (hU_const t ht) Q hQ
  have hq_vanish_rect : ∀ Q ∈ qIdeal, MvPolynomial.aeval (distVec (unitRectConfig u_star)) Q = 0 :=
    hq_vanish hu_coll hu_cent hu_I hu_U
  -- Prove `inertiaSumMvPoly6`, `-planarGramClearedMvPoly6`, `potentialClearingMvPoly6 U0` ∈ `pIdeal`:
  let pIdeal : Ideal (MvPolynomial (Fin 6) ℂ) := qIdeal.comap sqDistSubstHom
  have hp_mem_iff : ∀ F : MvPolynomial (Fin 6) ℂ,
      F ∈ pIdeal ↔ MvPolynomial.aeval (fun e => (rL e) ^ 2) F = 0 := by
    intro F
    change φ (sqDistSubstHom F) = 0 ↔ _
    change MvPolynomial.aeval rL (sqDistSubstHom F) = 0 ↔ _
    rw [aeval_sqDistSubstHom]
  have hg0 : gKRhoNum K 0 = gKMrho * (4 * MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX1) := rfl
  have hg1 : gKRhoNum K 1 = gKMrho * (4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
      MvPolynomial.X 2 * MvPolynomial.X 3 * gKNX2) := rfl
  have hg2 : gKRhoNum K 2 = gKMrho * gKDtrue := rfl
  have hg3 : gKRhoNum K 3 = gKAK K := rfl
  have hg4 : gKRhoNum K 4 = gKMrho * (4 * MvPolynomial.X 0 * MvPolynomial.X 1 *
      MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 * gKNX3) := rfl
  have hg5 : gKRhoNum K 5 = gKMrho * (4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
      MvPolynomial.X 2 * MvPolynomial.X 3 * gKNX4) := rfl
  have hr2_eq : rL 2 = mkL4 (gKPlus K) / (mkL4 (MvPolynomial.C (U0 : ℂ)) * mkL4 gKMrho * mkL4 gKNS5) := by
    dsimp only [rL, gKDistNum, gKDistDen]
    rw [hg2]
    simp only [map_mul, map_pow]
    rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hU0_L_ne (pow_ne_zero 2 hMrho_ne)) hD_ne) hNS5_ne)
      (mul_ne_zero (mul_ne_zero hU0_L_ne hMrho_ne) hNS5_ne)]
    ring
  have hr2_sq : (rL 2) ^ 2 = 4 * mkL4 gKDtrue / mkL4 gKNI5 := by
    have hsq_id := congrArg mkL4 (gKPlus_sq_sub_gKPoly U0)
    change mkL4 (gKNI5 * (gKPlus K ^ 2 - gKPoly K)) =
      mkL4 (4 * gKDtrue * (MvPolynomial.C (U0 : ℂ) * gKMrho * gKNS5) ^ 2) at hsq_id
    simp only [map_mul, map_sub, map_pow, map_ofNat, hmkL4_GK, sub_zero] at hsq_id
    rw [hr2_eq, div_pow]
    have hden2 : (mkL4 (MvPolynomial.C (U0 : ℂ)) * mkL4 gKMrho * mkL4 gKNS5) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hU0_L_ne hMrho_ne) hNS5_ne)
    rw [div_eq_div_iff hden2 hNI5_ne]
    linear_combination hsq_id
  have hAK_sq : (mkL4 (gKAK K)) ^ 2 = (mkL4 gKMrho) ^ 2 * mkL4 gKDtrue * mkL4 gKNS5 := by
    have hgk_m : gKPoly K = gKAK K ^ 2 - gKMrho ^ 2 * gKDtrue * gKNS5 := by
      unfold gKPoly gKMrho; ring
    have h0 : mkL4 (gKAK K ^ 2 - gKMrho ^ 2 * gKDtrue * gKNS5) = 0 := hgk_m ▸ hmkL4_GK
    rw [map_sub, map_pow, map_mul, map_mul, map_pow] at h0
    exact sub_eq_zero.mp h0
  have hPlus_ne : mkL4 (gKPlus K) ≠ 0 := by
    intro h0
    have h20 : (rL 2) ^ 2 = 0 := by rw [hr2_eq, h0, zero_div, zero_pow (by decide)]
    rw [hr2_sq] at h20
    exact (div_ne_zero (mul_ne_zero (by norm_num) hD_ne) hNI5_ne) h20
  let lam4 : L4 := (rL 2) ^ 2 / mkL4 gKDtrue
  have hrL_sq_S : ∀ e : Fin 6, (rL e) ^ 2 = lam4 * mkL4 (gKSqPoly e) := by
    intro e
    dsimp only [lam4]
    have hD_def : mkL4 gKDtrue =
        16 * mkL4 (MvPolynomial.X 0) ^ 2 * mkL4 (MvPolynomial.X 1) ^ 2 *
          mkL4 (MvPolynomial.X 2) ^ 2 * mkL4 (MvPolynomial.X 3) ^ 2 := by
      unfold gKDtrue; simp [map_mul, map_pow, map_ofNat]
    fin_cases e
    · rw [hr2_eq]
      dsimp only [Fin.zero_eta, rL, gKDistNum, gKRhoNum, gKDistDen, gKSqPoly]
      simp only [map_mul, map_pow, map_ofNat]
      rw [hD_def]
      field_simp [hU0_L_ne, hMrho_ne, hNS5_ne, hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
      ring
    · rw [hr2_eq]
      dsimp only [Fin.mk_one, rL, gKDistNum, gKRhoNum, gKDistDen, gKSqPoly]
      simp only [map_mul, map_pow, map_ofNat]
      rw [hD_def]
      field_simp [hU0_L_ne, hMrho_ne, hNS5_ne, hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
      ring
    · dsimp only [Fin.reduceFinMk, gKSqPoly]
      rw [div_mul_cancel₀ _ hD_ne]
    · rw [hr2_eq]
      dsimp only [Fin.reduceFinMk, rL, gKDistNum, gKRhoNum, gKDistDen, gKSqPoly]
      simp only [map_mul, map_pow]
      rw [div_pow, mul_pow, hAK_sq]
      field_simp [hU0_L_ne, hMrho_ne, hD_ne, hNS5_ne]
    · rw [hr2_eq]
      dsimp only [Fin.reduceFinMk, rL, gKDistNum, gKRhoNum, gKDistDen, gKSqPoly]
      simp only [map_mul, map_pow, map_ofNat]
      rw [hD_def]
      field_simp [hU0_L_ne, hMrho_ne, hNS5_ne, hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
      ring
    · rw [hr2_eq]
      dsimp only [Fin.reduceFinMk, rL, gKDistNum, gKRhoNum, gKDistDen, gKSqPoly]
      simp only [map_mul, map_pow, map_ofNat]
      rw [hD_def]
      field_simp [hU0_L_ne, hMrho_ne, hNS5_ne, hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
      ring
  have hp_F1 : inertiaSumMvPoly6 ∈ pIdeal := by
    rw [hp_mem_iff]
    unfold inertiaSumMvPoly6
    rw [map_sub, map_sum, Fin.sum_univ_six]
    simp only [MvPolynomial.aeval_X, map_ofNat, hrL_sq_S]
    have hsum_S : ∑ e : Fin 6, gKSqPoly e = gKNI5 := by
      rw [Fin.sum_univ_six]; unfold gKSqPoly gKNI5; ring
    have hsum_L := congrArg mkL4 hsum_S
    rw [map_sum, Fin.sum_univ_six] at hsum_L
    calc lam4 * mkL4 (gKSqPoly 0) +
          lam4 * mkL4 (gKSqPoly 1) +
          lam4 * mkL4 (gKSqPoly 2) +
          lam4 * mkL4 (gKSqPoly 3) +
          lam4 * mkL4 (gKSqPoly 4) +
          lam4 * mkL4 (gKSqPoly 5) - 4
        = lam4 *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 1) + mkL4 (gKSqPoly 2) +
             mkL4 (gKSqPoly 3) + mkL4 (gKSqPoly 4) + mkL4 (gKSqPoly 5)) - 4 := by ring
      _ = ((4 * mkL4 gKDtrue / mkL4 gKNI5) / mkL4 gKDtrue) * mkL4 gKNI5 - 4 := by
          dsimp only [lam4]; rw [hsum_L, hr2_sq]
      _ = 0 := by field_simp [hD_ne, hNI5_ne]; ring
  have hp_F2 : -planarGramClearedMvPoly6 ∈ pIdeal := by
    apply pIdeal.neg_mem
    rw [hp_mem_iff]
    have h0 := congrArg mkL4 aeval_gKSqPoly_planarGramCleared
    rw [map_zero] at h0
    unfold planarGramClearedMvPoly6 at h0 ⊢
    simp only [map_add, map_sub, map_mul, map_ofNat, MvPolynomial.aeval_X, hrL_sq_S] at h0 ⊢
    calc (lam4 * mkL4 (gKSqPoly 0)) *
            (4 * (lam4 * mkL4 (gKSqPoly 1)) * (lam4 * mkL4 (gKSqPoly 2)) -
              (lam4 * mkL4 (gKSqPoly 1) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 5)) *
              (lam4 * mkL4 (gKSqPoly 1) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 5))) -
          (lam4 * mkL4 (gKSqPoly 2)) *
            (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 1) - lam4 * mkL4 (gKSqPoly 3)) *
            (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 1) - lam4 * mkL4 (gKSqPoly 3)) -
          (lam4 * mkL4 (gKSqPoly 1)) *
            (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 4)) *
            (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 4)) +
          (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 1) - lam4 * mkL4 (gKSqPoly 3)) *
            (lam4 * mkL4 (gKSqPoly 0) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 4)) *
            (lam4 * mkL4 (gKSqPoly 1) + lam4 * mkL4 (gKSqPoly 2) - lam4 * mkL4 (gKSqPoly 5))
        = lam4 ^ 3 * (mkL4 (gKSqPoly 0) *
            (4 * mkL4 (gKSqPoly 1) * mkL4 (gKSqPoly 2) -
              (mkL4 (gKSqPoly 1) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 5)) *
              (mkL4 (gKSqPoly 1) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 5))) -
          mkL4 (gKSqPoly 2) *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 1) - mkL4 (gKSqPoly 3)) *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 1) - mkL4 (gKSqPoly 3)) -
          mkL4 (gKSqPoly 1) *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 4)) *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 4)) +
          (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 1) - mkL4 (gKSqPoly 3)) *
            (mkL4 (gKSqPoly 0) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 4)) *
            (mkL4 (gKSqPoly 1) + mkL4 (gKSqPoly 2) - mkL4 (gKSqPoly 5))) := by ring
      _ = lam4 ^ 3 * 0 := by rw [h0]
      _ = 0 := mul_zero _
  have hp_F3 : potentialClearingMvPoly6 U0 ∈ pIdeal := by
    rw [hp_mem_iff]
    let ψ6 : MvPolynomial (Fin 6) ℂ →+* L4 :=
      (MvPolynomial.aeval (fun e : Fin 6 => (rL e) ^ 2)).toRingHom
    let r_nat : ℕ → L4 := fun j => if h : j < 6 then rL ⟨j, h⟩ else 0
    have hr_nat : ∀ j, (r_nat j) ^ 2 = ψ6 (potentialVarSeq j) := by
      intro j; dsimp [r_nat, potentialVarSeq, ψ6]
      by_cases hj : j < 6 <;> simp [hj]
    unfold potentialClearingMvPoly6
    change ψ6 (normAllQT potentialVarSeq 6 (potentialRelQT U0)) = 0
    rw [normAllQT_eq_zero_iff potentialVarSeq ψ6 r_nat hr_nat 6 (potentialRelQT U0)]
    refine ⟨fun _ => true, ?_⟩
    simp only [↓reduceIte]
    have hg : ∀ e : Fin 6, evalQT ψ6 r_nat 6 (genQT 6 e) = rL e := fun e => by
      rw [evalQT_gen]; dsimp [r_nat]; simp only [e.2, ↓reduceIte]
    unfold potentialRelQT
    dsimp only
    simp only [evalQT_sub, evalQT_smulBase, evalQT_add, evalQT_mul potentialVarSeq ψ6 r_nat hr_nat 6, hg]
    have hψU : ψ6 (MvPolynomial.C (U0 : ℂ)) = mkL4 (MvPolynomial.C (U0 : ℂ)) := by
      dsimp [ψ6]; simp
    rw [hψU]
    have hrL_ne : ∀ e : Fin 6, rL e ≠ 0 := by
      intro e
      dsimp only [rL]
      refine div_ne_zero ?_ hDen_ne
      unfold gKDistNum
      rw [map_mul]
      refine mul_ne_zero hPlus_ne ?_
      fin_cases e
      · dsimp [gKRhoNum]; simp only [map_mul, map_pow, map_ofNat]
        exact mul_ne_zero hMrho_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) (hX_ne 0)) (hX_ne 1)) (pow_ne_zero 2 (hX_ne 2)))
          (pow_ne_zero 2 (hX_ne 3))) hNX1_ne)
      · dsimp [gKRhoNum]; simp only [map_mul, map_pow, map_ofNat]
        exact mul_ne_zero hMrho_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hX_ne 0))) (pow_ne_zero 2 (hX_ne 1)))
          (hX_ne 2)) (hX_ne 3)) hNX2_ne)
      · dsimp [gKRhoNum]; rw [map_mul]; exact mul_ne_zero hMrho_ne hD_ne
      · dsimp [gKRhoNum]; exact hAK_ne
      · dsimp [gKRhoNum]; simp only [map_mul, map_pow, map_ofNat]
        exact mul_ne_zero hMrho_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) (hX_ne 0)) (hX_ne 1)) (pow_ne_zero 2 (hX_ne 2)))
          (pow_ne_zero 2 (hX_ne 3))) hNX3_ne)
      · dsimp [gKRhoNum]; simp only [map_mul, map_pow, map_ofNat]
        exact mul_ne_zero hMrho_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hX_ne 0))) (pow_ne_zero 2 (hX_ne 1)))
          (hX_ne 2)) (hX_ne 3)) hNX4_ne)
    have hinv_sum :
        (rL 0)⁻¹ + (rL 1)⁻¹ + (rL 2)⁻¹ + (rL 3)⁻¹ + (rL 4)⁻¹ + (rL 5)⁻¹ =
          mkL4 (MvPolynomial.C (U0 : ℂ)) := by
      have hD_def : mkL4 gKDtrue =
          16 * mkL4 (MvPolynomial.X 0) ^ 2 * mkL4 (MvPolynomial.X 1) ^ 2 *
            mkL4 (MvPolynomial.X 2) ^ 2 * mkL4 (MvPolynomial.X 3) ^ 2 := by
        unfold gKDtrue; simp [map_mul, map_pow, map_ofNat]
      have hP4_def : mkL4 gKP4 = mkL4 gKNX1 * mkL4 gKNX3 * mkL4 gKNX2 * mkL4 gKNX4 := by
        unfold gKP4; simp [map_mul]
      have hNSig4_def : mkL4 gKNSig4 =
          mkL4 gKP4 +
          4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) *
            (mkL4 gKNX1 + mkL4 gKNX3) * mkL4 gKNX2 * mkL4 gKNX4 +
          4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) *
            (mkL4 gKNX2 + mkL4 gKNX4) * mkL4 gKNX1 * mkL4 gKNX3 := by
        unfold gKNSig4; simp [map_add, map_mul, map_ofNat]
      have hPlus_rel : mkL4 (gKPlus K) =
          mkL4 (gKAK K) + 2 * mkL4 gKNI5 * mkL4 gKNSig4 ^ 2 * mkL4 gKNS5 := by
        have h1 : gKPlus K = gKAK K + 2 * gKNI5 * gKNSig4 ^ 2 * gKNS5 := by
          unfold gKPlus gKAK; ring
        rw [h1]; simp [map_add, map_mul, map_pow, map_ofNat]
      have hMrho_def : mkL4 gKMrho = 2 * mkL4 gKP4 * mkL4 gKNI5 * mkL4 gKNSig4 := by
        unfold gKMrho; simp [map_mul, map_ofNat]
      have hi0 : (rL 0)⁻¹ = (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX1) := by
        dsimp only [rL, gKDistNum, gKDistDen]
        rw [hg0, hg2]
        simp only [map_mul, map_pow, map_ofNat]
        rw [hD_def]
        field_simp [hPlus_ne, hU0_L_ne, hMrho_ne, hNS5_ne, hNX1_ne,
          hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
        ring
      have hi1 : (rL 1)⁻¹ = (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX2) := by
        dsimp only [rL, gKDistNum, gKDistDen]
        rw [hg1, hg2]
        simp only [map_mul, map_pow, map_ofNat]
        rw [hD_def]
        field_simp [hPlus_ne, hU0_L_ne, hMrho_ne, hNS5_ne, hNX2_ne,
          hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
        ring
      have hi4 : (rL 4)⁻¹ = (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX3) := by
        dsimp only [rL, gKDistNum, gKDistDen]
        rw [hg4, hg2]
        simp only [map_mul, map_pow, map_ofNat]
        rw [hD_def]
        field_simp [hPlus_ne, hU0_L_ne, hMrho_ne, hNS5_ne, hNX3_ne,
          hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
        ring
      have hi5 : (rL 5)⁻¹ = (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX4) := by
        dsimp only [rL, gKDistNum, gKDistDen]
        rw [hg5, hg2]
        simp only [map_mul, map_pow, map_ofNat]
        rw [hD_def]
        field_simp [hPlus_ne, hU0_L_ne, hMrho_ne, hNS5_ne, hNX4_ne,
          hX_ne 0, hX_ne 1, hX_ne 2, hX_ne 3]
        ring
      have hi3 : (rL 3)⁻¹ = (rL 2)⁻¹ * (mkL4 (gKAK K) / (mkL4 gKMrho * mkL4 gKNS5)) := by
        have h3a : (rL 3)⁻¹ = (rL 2)⁻¹ * (mkL4 gKMrho * mkL4 gKDtrue / mkL4 (gKAK K)) := by
          dsimp only [rL, gKDistNum, gKDistDen]
          rw [hg3, hg2]
          simp only [map_mul, map_pow]
          field_simp [hPlus_ne, hU0_L_ne, hMrho_ne, hD_ne, hNS5_ne, hAK_ne]
        have h3b : mkL4 gKMrho * mkL4 gKDtrue / mkL4 (gKAK K) =
            mkL4 (gKAK K) / (mkL4 gKMrho * mkL4 gKNS5) := by
          rw [div_eq_div_iff hAK_ne (mul_ne_zero hMrho_ne hNS5_ne)]
          linear_combination -hAK_sq
        rw [h3a, h3b]
      have h5sum :
          4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX1 +
          4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX2 + 1 +
          4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX3 +
          4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX4 =
          mkL4 gKNSig4 / mkL4 gKP4 := by
        rw [hNSig4_def, hP4_def]
        field_simp [hNX1_ne, hNX3_ne, hNX2_ne, hNX4_ne]
        ring
      rw [hi0, hi1, hi3, hi4, hi5]
      calc (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX1) +
            (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX2) +
            (rL 2)⁻¹ +
            (rL 2)⁻¹ * (mkL4 (gKAK K) / (mkL4 gKMrho * mkL4 gKNS5)) +
            (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX3) +
            (rL 2)⁻¹ * (4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX4)
          = (rL 2)⁻¹ * ((4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX1 +
              4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX2 + 1 +
              4 * mkL4 (MvPolynomial.X 0) * mkL4 (MvPolynomial.X 1) / mkL4 gKNX3 +
              4 * mkL4 (MvPolynomial.X 2) * mkL4 (MvPolynomial.X 3) / mkL4 gKNX4) +
              mkL4 (gKAK K) / (mkL4 gKMrho * mkL4 gKNS5)) := by ring
        _ = ((mkL4 (MvPolynomial.C (U0 : ℂ)) * mkL4 gKMrho * mkL4 gKNS5) / mkL4 (gKPlus K)) *
              (mkL4 gKNSig4 / mkL4 gKP4 + mkL4 (gKAK K) / (mkL4 gKMrho * mkL4 gKNS5)) := by
            rw [h5sum, hr2_eq, inv_div]
        _ = mkL4 (MvPolynomial.C (U0 : ℂ)) := by
            field_simp [hPlus_ne, hP4_ne, hMrho_ne, hNS5_ne]
            rw [hPlus_rel, hMrho_def]; ring
    have h0 := hrL_ne 0; have h1 := hrL_ne 1; have h2 := hrL_ne 2
    have h3 := hrL_ne 3; have h4 := hrL_ne 4; have h5 := hrL_ne 5
    rw [← hinv_sum]
    field_simp [h0, h1, h2, h3, h4, h5]
    ring
  -- Dimension comparison: `ringKrullDim (ℂ[r] ⧸ qIdeal) ≤ 3` vs `ringKrullDim (ℂ[r] ⧸ distVanishingIdeal) = 3`!
  have hdim_q_le_3 : ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ qIdeal) ≤ 3 := by
    rw [ringKrullDim_quotient_eq_comap_sqDistSubstHom qIdeal]
    exact ringKrullDim_le_three_of_contains_level_relations U0 pIdeal hp_F1 hp_F2 hp_F3
  have hdim_dist_eq_3 :
      ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ distVanishingIdeal a b z) = 3 := by
    rw [ringKrullDim_quotient_eq_comap_sqDistSubstHom (distVanishingIdeal a b z),
        distVanishingIdeal_comap_sqDistSubstHom]
    exact hdim3
  -- If `P_dist ∉ qIdeal`, prepending `⊥` in `ℂ[r] ⧸ qIdeal` to a length-3 chain from `ℂ[r] ⧸ distVanishingIdeal`
  -- gives a length-4 chain in `ℂ[r] ⧸ qIdeal`, contradicting `hdim_q_le_3`!
  by_cases hP_in_q : P_dist ∈ qIdeal
  · exact hP_ne_rect (hq_vanish_rect P_dist hP_in_q)
  · have hex_l3 : ∃ l : LTSeries (PrimeSpectrum (MvPolynomial (Fin 6) ℂ ⧸ distVanishingIdeal a b z)),
        3 ≤ l.length := by
      by_contra hno
      have hno' : ∀ l : LTSeries (PrimeSpectrum (MvPolynomial (Fin 6) ℂ ⧸ distVanishingIdeal a b z)),
          l.length < 3 := fun l => not_le.mp fun h => hno ⟨l, h⟩
      have hle2 : ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ distVanishingIdeal a b z) ≤ 2 := by
        refine iSup_le fun l => ?_
        have hl : l.length ≤ 2 := by have := hno' l; omega
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hl)
      rw [hdim_dist_eq_3] at hle2
      exact absurd hle2 (by decide)
    obtain ⟨l3, hl3_len⟩ := hex_l3
    let π : (MvPolynomial (Fin 6) ℂ ⧸ qIdeal) →+*
        (MvPolynomial (Fin 6) ℂ ⧸ distVanishingIdeal a b z) :=
      Ideal.quotientMap (distVanishingIdeal a b z) (RingHom.id _) hq_le_traj
    have hπ_surj : Function.Surjective π :=
      Ideal.quotientMap_surjective Function.surjective_id
    have hπ_inj_comap : Function.Injective (PrimeSpectrum.comap π) :=
      PrimeSpectrum.comap_injective_of_surjective π hπ_surj
    let l3_q : LTSeries (PrimeSpectrum (MvPolynomial (Fin 6) ℂ ⧸ qIdeal)) :=
      { length := l3.length
        toFun := fun i => PrimeSpectrum.comap π (l3 i)
        step := fun i => by
          have hstep := l3.step i
          have hle : PrimeSpectrum.comap π (l3 (Fin.castSucc i)) ≤
              PrimeSpectrum.comap π (l3 i.succ) :=
            Ideal.comap_mono hstep.le
          exact lt_of_le_of_ne hle (fun heq => hstep.ne (hπ_inj_comap heq)) }
    have : IsDomain (MvPolynomial (Fin 6) ℂ ⧸ qIdeal) := Ideal.Quotient.isDomain qIdeal
    let p_bot : PrimeSpectrum (MvPolynomial (Fin 6) ℂ ⧸ qIdeal) := ⟨⊥, Ideal.isPrime_bot⟩
    have hp_bot_lt : p_bot < RelSeries.head l3_q := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      let x_bar : MvPolynomial (Fin 6) ℂ ⧸ qIdeal := Ideal.Quotient.mk qIdeal P_dist
      have hx_ne : x_bar ≠ 0 := fun h0 =>
        hP_in_q (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hx_in_head : x_bar ∈ (RelSeries.head l3_q).asIdeal := by
        change π x_bar ∈ (l3 0).asIdeal
        have hπx : π x_bar = 0 := by
          change Ideal.Quotient.mk (distVanishingIdeal a b z) P_dist = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem_traj
        rw [hπx]
        exact (l3 0).asIdeal.zero_mem
      rw [← heq] at hx_in_head
      exact hx_ne (Ideal.mem_bot.mp hx_in_head)
    let l4_q : LTSeries (PrimeSpectrum (MvPolynomial (Fin 6) ℂ ⧸ qIdeal)) :=
      l3_q.cons p_bot hp_bot_lt
    have hl4_len : 4 ≤ l4_q.length := by
      have hcons_len : l4_q.length = l3_q.length + 1 := by simp [l4_q]
      have h3q : l3_q.length = l3.length := rfl
      omega
    have h4_le_dim : (4 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 6) ℂ ⧸ qIdeal) :=
      le_iSup_of_le l4_q (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hl4_len))
    exact absurd (h4_le_dim.trans hdim_q_le_3) (by decide)

end Saari.EqualMass
