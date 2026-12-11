import Saari.EqualMassDimOne.Interface.Curve
import Saari.EqualMassDimTwo.Quadric

/-!
# Equal-Mass (`no_dim_two`): the dimension-two differential phase surface (`0 sorry`)

The analogue of `DimOneCurveModel` for `sqDistZariskiDim = 2`. The construction is the first half of
`exists_dimOneCurveModel` (stabilized prime differential jet ideal, fraction field `L`, derivation,
conserved quantities). In place of the places of a curve, it records the Krull dimension of the
squared-distance image: `ringKrullDim (aeval Z).range = 2`. On the stabilized subinterval the
dimension is `≤ 2`, positive, and not `1` (by `no_dim_one`), hence `2`.
-/

open scoped BigOperators Polynomial nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

namespace DimTwoSurface

private lemma aeval_map_real_to_complex_jet {m : ℕ} (γ : Fin m → ℝ) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.aeval (fun k => ((γ k : ℝ) : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.aeval γ P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp => simp [map_mul, ihp]



lemma aeval_jetRecip' (z w : Fin 4 → ℂ) {i j : Fin 4} (hij : i ≠ j) :
    MvPolynomial.aeval (jetStateC z w) (jetRecip i j) = (‖z j - z i‖)⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [jetRecip, jetRecipIdx, jetStateC] <;> rw [norm_sub_rev]


lemma eq_two_of_cases {d : WithBot ℕ∞} (h2 : d ≤ 2) (h0 : ¬ d ≤ 0) (h1 : d ≠ 1) : d = 2 := by
  cases d with
  | bot => exact absurd bot_le h0
  | coe x =>
    cases x with
    | top => exact absurd h2 (by decide)
    | coe n =>
      match n with
      | 0 => exact absurd le_rfl h0
      | 1 => exact absurd rfl h1
      | 2 => rfl
      | m + 3 =>
        exfalso
        have hge : (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((m + 3 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))
        exact absurd (hge.trans h2) (by decide)

end DimTwoSurface

open DimTwoSurface

/-- Complete 2D differential phase surface model of a centered unit-inertia equal-mass
Newtonian trajectory with `sqDistZariskiDim = 2` (after stabilization). -/
structure DimTwoSurfaceModel where
  L : Type
  [instField : Field L]
  [instCharZero : CharZero L]
  [instAlgC : Algebra ℂ L]
  D : Derivation ℂ L L
  U0 : ℝ
  L0 : ℝ
  hU0_sq : 54 ≤ U0 ^ 2
  hUL_pos : 0 < U0 - L0 ^ 2
  x : Fin 17 → L
  Z : Fin 6 → L
  r : Fin 6 → L
  hZ_def : ∀ e : Fin 6, Z e = MvPolynomial.aeval x (jetSqDistC e)
  hr_def : ∀ e : Fin 6, r e = x (jetEdgeRecipIdx e)
  hZr_inv : ∀ e : Fin 6, Z e * (r e) ^ 2 = 1
  hZ_sum : (∑ e : Fin 6, Z e) = 4
  hZ_gram : MvPolynomial.aeval Z planarGramClearedMvPoly6 = 0
  hr_sum : (∑ e : Fin 6, r e) = algebraMap ℂ L (U0 : ℂ)
  hx0_r13 : x 0 * x 13 = 1
  hInertia0 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetInertia17) = 0
  hKin : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6) =
    algebraMap ℂ L ((4 * U0 : ℝ) : ℂ)
  hAng : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6) =
    algebraMap ℂ L ((4 * L0 : ℝ) : ℂ)
  hODE : ∀ k : Fin 17, D (x k) = MvPolynomial.aeval x (jetFlow17C k)
  hdimZ : ringKrullDim
    ((MvPolynomial.aeval Z : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] L) : MvPolynomial (Fin 6) ℂ →+* L).range = 2
  a_s : ℝ
  b_s : ℝ
  hab_s : a_s < b_s
  z_s : ℝ → Fin 4 → ℂ
  w_s : ℝ → Fin 4 → ℂ
  hSol_s : IsNewtonianSolutionC 1 m4 a_s b_s z_s w_s
  hcent_s : ∀ t : ℝ, centerOfMassC m4 (z_s t) = 0
  hI_s : ∀ t ∈ Ioo a_s b_s, momentOfInertiaC m4 (z_s t) = 1
  hU_s : ∀ t ∈ Ioo a_s b_s, potentialEnergyC 1 m4 (z_s t) = U0
  hL_s : ∀ t ∈ Ioo a_s b_s, angularMomentumC m4 (z_s t) (w_s t) = L0
  haeval_zero_iff : ∀ F : MvPolynomial (Fin 17) ℂ,
    MvPolynomial.aeval x F = 0 ↔
      ∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z_s w_s t) F = 0

attribute [instance] DimTwoSurfaceModel.instField DimTwoSurfaceModel.instCharZero
  DimTwoSurfaceModel.instAlgC

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
/-- **Dimension-two differential phase surface (`0 sorry`).** Every centered unit-inertia
equal-mass Newtonian trajectory with `54 ≤ U²` and `sqDistZariskiDim a b z = 2` produces a
`DimTwoSurfaceModel`, given `no_dim_one` (used on the stabilized subinterval). -/
theorem exists_dimTwoSurfaceModel
    (hno1 : ∀ (a b : ℝ) (z w : ℝ → Fin 4 → ℂ),
      IsNewtonianSolutionC 1 m4 a b z w →
      (∀ t, centerOfMassC m4 (z t) = 0) →
      (∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1) →
      (∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2) →
      sqDistZariskiDim a b z = 1 → False)
    {a b : ℝ} {z w : ℝ → Fin 4 → ℂ}
    (hSol : IsNewtonianSolutionC 1 m4 a b z w)
    (hcent : ∀ t : ℝ, centerOfMassC m4 (z t) = 0)
    (hI : ∀ t ∈ Ioo a b, momentOfInertiaC m4 (z t) = 1)
    (hU_ge : ∀ t ∈ Ioo a b, 54 ≤ potentialEnergyC 1 m4 (z t) ^ 2)
    (hdim2 : sqDistZariskiDim a b z = 2) :
    Nonempty DimTwoSurfaceModel := by
  classical
  -- 1. Stabilize to a nonempty subinterval `Ioo a_s b_s ⊆ Ioo a b` with prime differential `P₁₇`:
  obtain ⟨a_s, b_s, ha_s, hab_s, hb_s, hP17_prime, hP17_diff, _, hdim_le, hpos_pres⟩ :=
    exists_prime_diff_jetVanishingIdeal hSol hcent hI
  have hsub_ab : Ioo a_s b_s ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt ha_s ht.1, lt_of_lt_of_le ht.2 hb_s⟩
  have hnot_le0 : ¬(sqDistZariskiDim a b z ≤ 0) := by
    rw [hdim2]; decide
  have hSol_s : IsNewtonianSolutionC 1 m4 a_s b_s z w :=
    { hab := hab_s
      hG := hSol.hG
      hm := hSol.hm
      collisionFree := fun t ht => hSol.collisionFree t (hsub_ab ht)
      hasDeriv_pos := fun t ht => hSol.hasDeriv_pos t (hsub_ab ht)
      hasDeriv_vel := fun t ht => hSol.hasDeriv_vel t (hsub_ab ht) }
  have hI_s : ∀ t ∈ Ioo a_s b_s, momentOfInertiaC m4 (z t) = 1 :=
    fun t ht => hI t (hsub_ab ht)
  obtain ⟨_, U0, _, hU_const, h2T_const⟩ :=
    constant_inertia_virial (by decide : 2 ≤ 4) hSol_s hcent hI_s
  let t_mid := (a_s + b_s) / 2
  have ht_mid : t_mid ∈ Ioo a_s b_s :=
    ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
  have hU0_sq : 54 ≤ U0 ^ 2 := by
    rw [← hU_const t_mid ht_mid]
    exact hU_ge t_mid (hsub_ab ht_mid)
  let L0 : ℝ := angularMomentumC m4 (z t_mid) (w t_mid)
  have hL_const : ∀ t ∈ Ioo a_s b_s, angularMomentumC m4 (z t) (w t) = L0 := fun t ht =>
    is_const_of_hasDerivAt_zero
      (fun u hu => hasDerivAt_angularMomentumC_zero hSol_s hu) ht ht_mid
  have hUL_pos : 0 < U0 - L0 ^ 2 :=
    sub_angMom_sq_pos_of_not_zariskiDim_le_zero hSol_s hcent hI_s
      (hpos_pres hnot_le0) hU_const h2T_const hL_const
  have hw_cent : ∀ t ∈ Ioo a_s b_s, centerOfMassC m4 (w t) = 0 := by
    intro t ht
    have hd_c : HasDerivAt (fun s => centerOfMassC m4 (z s)) (centerOfMassC m4 (w t)) t := by
      unfold centerOfMassC
      have hd_sum0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 4)))
        (A := fun (i : Fin 4) (s : ℝ) => (m4 i : ℂ) * z s i)
        fun i _ => (hSol_s.hasDeriv_pos t ht i).const_mul (m4 i : ℂ)
      have hfn : (∑ i ∈ (Finset.univ : Finset (Fin 4)), fun s : ℝ => (m4 i : ℂ) * z s i) =
          fun s : ℝ => ∑ i : Fin 4, (m4 i : ℂ) * z s i :=
        funext fun s => Finset.sum_apply s Finset.univ _
      rw [hfn] at hd_sum0
      exact hd_sum0.const_mul (totalMass m4 : ℂ)⁻¹
    have hzero_c : (fun s => centerOfMassC m4 (z s)) = fun _ => 0 := funext hcent
    rw [hzero_c] at hd_c
    exact hd_c.unique (hasDerivAt_const t (0 : ℂ))
  -- 2. Domain `A₁₇ = ℂ[X₀..X₁₆] ⧸ P₁₇`, fraction field `L`, derivation `D_L`, & `A_Z ↪ A₁₇`:
  let P17 := jetVanishingIdeal17 a_s b_s z w
  haveI : P17.IsPrime := hP17_prime
  let A17 := MvPolynomial (Fin 17) ℂ ⧸ P17
  haveI : IsDomain A17 := Ideal.Quotient.isDomain P17
  let D17 : Derivation ℂ A17 A17 :=
    quotientDerivation (polyLieDerivationC jetFlow17C) P17 hP17_diff
  let L := FractionRing A17
  haveI : CharZero A17 :=
    ⟨fun m n hmn => by
      have h1 : algebraMap ℂ A17 (m : ℂ) = algebraMap ℂ A17 (n : ℂ) := by
        rw [map_natCast, map_natCast]; exact hmn
      exact Nat.cast_injective (R := ℂ) ((algebraMap ℂ A17).injective h1)⟩
  haveI : CharZero L :=
    ⟨fun m n hmn => by
      have h1 : algebraMap A17 L (m : A17) = algebraMap A17 L (n : A17) := by
        rw [map_natCast, map_natCast]; exact hmn
      exact Nat.cast_injective (R := A17) ((IsFractionRing.injective A17 L) h1)⟩
  let D_L : Derivation ℂ L L := fractionRingDerivation D17
  let ι17 : A17 →+* L := algebraMap A17 L
  have hι17_inj : Function.Injective ι17 := IsFractionRing.injective A17 L
  let mk17 : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] A17 := Ideal.Quotient.mkₐ ℂ P17
  let evL : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] L :=
    (IsScalarTower.toAlgHom ℂ A17 L).comp mk17
  let x : Fin 17 → L := fun k => evL (MvPolynomial.X k)
  have hevL_eq : ∀ F : MvPolynomial (Fin 17) ℂ, MvPolynomial.aeval x F = evL F := by
    intro F
    refine DFunLike.congr_fun ?_ F
    apply MvPolynomial.algHom_ext; intro k; simp [x]
  have hmem_P17_zero : ∀ F : MvPolynomial (Fin 17) ℂ,
      (∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z w t) F = 0) →
      MvPolynomial.aeval x F = 0 := by
    intro F hF
    rw [hevL_eq]
    have hP : F ∈ P17 := by
      dsimp only [P17]
      unfold jetVanishingIdeal17
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨t, ht, rfl⟩
      exact hF t ht
    change ι17 (Ideal.Quotient.mk P17 F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
  let Z : Fin 6 → L := fun e => MvPolynomial.aeval x (jetSqDistC e)
  let r : Fin 6 → L := fun e => x (jetEdgeRecipIdx e)
  -- Injection `A_Z ↪ A₁₇`:
  let IZ := sqDistVanishingIdeal a_s b_s z
  let sqToJet : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 17) ℂ :=
    MvPolynomial.aeval jetSqDistC
  have haeval_sqToJet : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (v : Fin 17 → R)
      (F : MvPolynomial (Fin 6) ℂ),
      MvPolynomial.aeval v (sqToJet F) =
        MvPolynomial.aeval (fun e => MvPolynomial.aeval v (jetSqDistC e)) F := by
    intro R _ _ v F
    have hhom : (MvPolynomial.aeval v).comp sqToJet =
        MvPolynomial.aeval (fun e => MvPolynomial.aeval v (jetSqDistC e)) := by
      apply MvPolynomial.algHom_ext
      intro e; simp [sqToJet]
    exact DFunLike.congr_fun hhom F
  have hcomap_P17 : P17.comap sqToJet = IZ := by
    ext F
    dsimp only [P17, IZ]
    unfold jetVanishingIdeal17 sqDistVanishingIdeal
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · rintro h _ ⟨t, ht, rfl⟩
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have h1 := h (jetCurveCC z w t) ⟨t, ht, rfl⟩
      have hcomp : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet F) =
          MvPolynomial.aeval (sqDistVec (z t)) F := by
        rw [haeval_sqToJet]
        have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
            sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
        rw [hfn]
      dsimp only [Function.comp_apply]
      rwa [hcomp] at h1
    · rintro h _ ⟨t, ht, rfl⟩
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hcomp : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet F) =
          MvPolynomial.aeval (sqDistVec (z t)) F := by
        rw [haeval_sqToJet]
        have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
            sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
        rw [hfn]
      rw [hcomp]
      exact h ((sqDistVec ∘ z) t) ⟨t, ht, rfl⟩
  haveI : IZ.IsPrime := hcomap_P17 ▸ Ideal.IsPrime.comap sqToJet
  let AZ := MvPolynomial (Fin 6) ℂ ⧸ IZ
  haveI : IsDomain AZ := Ideal.Quotient.isDomain IZ
  let ιZ17 : AZ →ₐ[ℂ] A17 :=
    Ideal.Quotient.liftₐ IZ (mk17.comp sqToJet) fun F hF => by
      change Ideal.Quotient.mk P17 (sqToJet F) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap_P17]
      exact hF
  have hιZ17_inj : Function.Injective ιZ17 := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rcases Ideal.Quotient.mk_surjective y with ⟨F, rfl⟩
    change Ideal.Quotient.mk P17 (sqToJet F) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap_P17] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  -- 3. Algebraic identities in `L`:
  have hODE : ∀ k : Fin 17, D_L (x k) = MvPolynomial.aeval x (jetFlow17C k) := by
    intro k
    rw [hevL_eq]
    change D_L (ι17 (Ideal.Quotient.mk P17 (MvPolynomial.X k))) =
      ι17 (Ideal.Quotient.mk P17 (jetFlow17C k))
    rw [fractionRingDerivation_algebraMap]
    change ι17 (Ideal.Quotient.mk P17 (polyLieDerivC jetFlow17C (MvPolynomial.X k))) = _
    congr 2
    unfold polyLieDerivC
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      have hp0 : MvPolynomial.pderiv m (MvPolynomial.X k : MvPolynomial (Fin 17) ℂ) = 0 := by
        rw [MvPolynomial.pderiv_X]; simp [hmk.symm]
      rw [hp0, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hZr_inv : ∀ e : Fin 6, Z e * (r e) ^ 2 = 1 := by
    intro e
    have hsub0 : MvPolynomial.aeval x
        (jetSqDistC e * (MvPolynomial.X (jetEdgeRecipIdx e)) ^ 2 - 1) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hne_e : z t (sqDistPair e).1 ≠ z t (sqDistPair e).2 :=
        (hSol_s.collisionFree t ht).ne (sqDistPair_fst_ne_snd e)
      have hpos_e : 0 < distEdge (z t) e :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne_e.symm)
      rw [map_sub, map_mul, map_pow, map_one, aeval_jetSqDistC hne03 e]
      have hrec : MvPolynomial.aeval (fun k => ((jetStateC (z t) (w t) k : ℝ) : ℂ))
          (MvPolynomial.X (jetEdgeRecipIdx e) : MvPolynomial (Fin 17) ℂ) =
          (((distEdge (z t) e)⁻¹ : ℝ) : ℂ) := by
        rw [MvPolynomial.aeval_X]
        dsimp only [jetEdgeRecipIdx]
        have h1 := aeval_jetRecip' (z t) (w t) (sqDistPair_fst_ne_snd e)
        unfold jetRecip at h1
        rw [MvPolynomial.aeval_X] at h1
        rw [h1]; rfl
      rw [hrec]
      dsimp only [sqDistVec_apply]
      have hpe_c : (distEdge (z t) e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos_e.ne'
      push_cast; field_simp [hpe_c]; ring
    rw [map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X] at hsub0
    exact sub_eq_zero.mp hsub0
  have hInertia0 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetInertia17) = 0 := by
    refine hmem_P17_zero _ fun t ht => ?_
    unfold jetCurveCC jetCurveC
    rw [aeval_map_real_to_complex_jet,
        aeval_jetInertia17 (hcent t) ((hSol_s.collisionFree t ht).ne (by decide)),
        hI_s t ht, sub_self, mul_zero, Complex.ofReal_zero]
  have hZ_sum : (∑ e : Fin 6, Z e) = 4 := by
    have h1 := hInertia0
    unfold jetInertia17 at h1
    rw [map_sub, map_sum, MvPolynomial.map_C, map_sub, map_sum, MvPolynomial.aeval_C] at h1
    have hsum_eq : (∑ e : Fin 6,
          MvPolynomial.aeval x
            (MvPolynomial.map (algebraMap ℝ ℂ)
              ((jetPos1 (sqDistPair e).2 - jetPos1 (sqDistPair e).1) ^ 2 +
                (jetPos2 (sqDistPair e).2 - jetPos2 (sqDistPair e).1) ^ 2))) =
        ∑ e : Fin 6, Z e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [Z, jetSqDistC, jetPos1C, jetPos2C]
      simp [map_add, map_sub, map_pow]
    rw [hsum_eq] at h1
    have hc4 : algebraMap ℂ L ((algebraMap ℝ ℂ) 4) = (4 : L) := by
      rw [map_ofNat, map_ofNat]
    rw [hc4] at h1
    exact sub_eq_zero.mp h1
  have hZ_gram : MvPolynomial.aeval Z planarGramClearedMvPoly6 = 0 := by
    have hcomp : MvPolynomial.aeval Z planarGramClearedMvPoly6 =
        MvPolynomial.aeval x (sqToJet planarGramClearedMvPoly6) :=
      (haeval_sqToJet x planarGramClearedMvPoly6).symm
    rw [hcomp]
    refine hmem_P17_zero _ fun t ht => ?_
    have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
    have hc2 : MvPolynomial.aeval (jetCurveCC z w t) (sqToJet planarGramClearedMvPoly6) =
        MvPolynomial.aeval (sqDistVec (z t)) planarGramClearedMvPoly6 := by
      rw [haeval_sqToJet]
      have hfn : (fun e => MvPolynomial.aeval (jetCurveCC z w t) (jetSqDistC e)) =
          sqDistVec (z t) := funext fun e => aeval_jetSqDistC (w := w t) hne03 e
      rw [hfn]
    rw [hc2]
    exact aeval_planarGramClearedMvPoly6_sqDistVec (z t)
  have hr_sum : (∑ e : Fin 6, r e) = algebraMap ℂ L (U0 : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetPotential6 - MvPolynomial.C (U0 : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C, aeval_jetPotential6,
          hU_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    have hpot_eq : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetPotential6) =
        ∑ e : Fin 6, r e := by
      unfold jetPotential6
      rw [Fin.sum_univ_six]
      dsimp only [r, jetEdgeRecipIdx, sqDistPair, Matrix.cons_val, jetRecipIdx]
      simp [map_add]
    rw [hpot_eq] at hsub0
    exact sub_eq_zero.mp hsub0
  have hx0_r13 : x 0 * x 13 = 1 := by
    have hsub0 : MvPolynomial.aeval x
        ((MvPolynomial.X 0 * MvPolynomial.X 13 - 1 : MvPolynomial (Fin 17) ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      have hne03 : z t 0 ≠ z t 3 := (hSol_s.collisionFree t ht).ne (by decide)
      have hpos : 0 < ‖z t 0 - z t 3‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne03)
      simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, jetCurveCC, jetCurveC, jetStateC]
      rw [norm_sub_rev (z t 3) (z t 0)]
      have hpc : (‖z t 0 - z t 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; rw [mul_inv_cancel₀ hpc, sub_self]
    rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hsub0
    exact sub_eq_zero.mp hsub0
  have hKin : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6) =
      algebraMap ℂ L ((4 * U0 : ℝ) : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetKineticSum6 -
          MvPolynomial.C ((4 * U0 : ℝ) : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C,
          aeval_jetKineticSum6 (hw_cent t ht) ((hSol_s.collisionFree t ht).ne (by decide)),
          h2T_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    exact sub_eq_zero.mp hsub0
  have hAng : MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6) =
      algebraMap ℂ L ((4 * L0 : ℝ) : ℂ) := by
    have hsub0 : MvPolynomial.aeval x
        (MvPolynomial.map (algebraMap ℝ ℂ) jetAngMomSum6 -
          MvPolynomial.C ((4 * L0 : ℝ) : ℂ)) = 0 := by
      refine hmem_P17_zero _ fun t ht => ?_
      unfold jetCurveCC jetCurveC
      rw [map_sub, aeval_map_real_to_complex_jet, MvPolynomial.aeval_C,
          aeval_jetAngMomSum6 (hcent t) (hw_cent t ht)
            ((hSol_s.collisionFree t ht).ne (by decide)),
          hL_const t ht]
      exact sub_self _
    rw [map_sub, MvPolynomial.aeval_C] at hsub0
    exact sub_eq_zero.mp hsub0
  -- 4. The subinterval has dimension exactly two.
  have hdim_s : sqDistZariskiDim a_s b_s z = 2 := by
    refine eq_two_of_cases (hdim_le.trans hdim2.le) (hpos_pres hnot_le0) fun h1 => ?_
    exact hno1 a_s b_s z w hSol_s hcent hI_s (fun t ht => hU_ge t (hsub_ab ht)) h1
  have hZ_AZ : ∀ Q : MvPolynomial (Fin 6) ℂ,
      MvPolynomial.aeval Z Q = ι17 (ιZ17 (Ideal.Quotient.mk IZ Q)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      change algebraMap ℂ L c = ι17 (ιZ17 (algebraMap ℂ AZ c))
      rw [ιZ17.commutes, ← IsScalarTower.algebraMap_apply ℂ A17 L]
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | mul_X p1 e ihp =>
      rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X]
      congr 1
      dsimp only [Z]
      rw [hevL_eq]
      change ι17 (mk17 (jetSqDistC e)) = ι17 (mk17 (sqToJet (MvPolynomial.X e)))
      dsimp only [sqToJet]
      rw [MvPolynomial.aeval_X]
  have hker : RingHom.ker ((MvPolynomial.aeval Z : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] L) :
      MvPolynomial (Fin 6) ℂ →+* L) = IZ := by
    ext Q
    rw [RingHom.mem_ker]
    change MvPolynomial.aeval Z Q = 0 ↔ Q ∈ IZ
    rw [hZ_AZ Q]
    constructor
    · intro h0
      have h1 : ιZ17 (Ideal.Quotient.mk IZ Q) = 0 :=
        hι17_inj (h0.trans (map_zero ι17).symm)
      have h2 : Ideal.Quotient.mk IZ Q = 0 := hιZ17_inj (h1.trans (map_zero ιZ17).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    · intro hQ
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hQ, map_zero, map_zero]
  have hdimZ : ringKrullDim
      ((MvPolynomial.aeval Z : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] L) :
        MvPolynomial (Fin 6) ℂ →+* L).range = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange _),
      ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hker)]
    exact hdim_s
  have haeval_zero_iff : ∀ F : MvPolynomial (Fin 17) ℂ,
      MvPolynomial.aeval x F = 0 ↔
        ∀ t ∈ Ioo a_s b_s, MvPolynomial.aeval (jetCurveCC z w t) F = 0 := fun F =>
    ⟨fun h0 t ht => by
      rw [hevL_eq] at h0
      have hmk0 : Ideal.Quotient.mk P17 F = 0 :=
        hι17_inj (h0.trans (map_zero ι17).symm)
      have hmem : F ∈ P17 := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      dsimp only [P17] at hmem
      unfold jetVanishingIdeal17 at hmem
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hmem
      exact hmem (jetCurveCC z w t) ⟨t, ht, rfl⟩,
     hmem_P17_zero F⟩
  exact ⟨{
    L := L
    D := D_L
    U0 := U0
    L0 := L0
    hU0_sq := hU0_sq
    hUL_pos := hUL_pos
    x := x
    Z := Z
    r := r
    hZ_def := fun _ => rfl
    hr_def := fun _ => rfl
    hZr_inv := hZr_inv
    hZ_sum := hZ_sum
    hZ_gram := hZ_gram
    hr_sum := hr_sum
    hx0_r13 := hx0_r13
    hInertia0 := hInertia0
    hKin := hKin
    hAng := hAng
    hODE := hODE
    hdimZ := hdimZ
    a_s := a_s
    b_s := b_s
    hab_s := hab_s
    z_s := z
    w_s := w
    hSol_s := hSol_s
    hcent_s := hcent
    hI_s := hI_s
    hU_s := hU_const
    hL_s := hL_const
    haeval_zero_iff := haeval_zero_iff }⟩

end Saari.EqualMass
