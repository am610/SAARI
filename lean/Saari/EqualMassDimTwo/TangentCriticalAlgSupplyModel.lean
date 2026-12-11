import Saari.EqualMassDimTwo.TangentInertial
import Saari.EqualMassDimTwo.TangentCriticalAlgSupplyBox

/-!
# Equal-Mass (`no_dim_two`, D2.6): inertial model with leading-coefficient data (`0 sorry`)

Producer form of the algebraicity supply for TeX Sections 4.14-4.17: at a tangential divisorial
place of finite shape there are a flow box `FB` (order clause, `d = ∂_ξ`, `0 ≤ m`) and an inertial
model `T` on it (`rr = emb r`, `U = U0`) carrying `DimTwoTangent.LeadData T`: residue field `κ`
(transcendence degree one), holonomy factor `θ`, leading coefficient `v` of the uniformiser and
leading coefficient `e` of the rotation gauge.

The proof repeats the construction of `exists_tangentInertialModel_aux` on the definitional box
`FlowBoxData.box` (the subalgebra `B` of the flow-box data contains the reoriented frame and the
unit `t` lifting the transcendence basis of the residue field).
-/

namespace Saari.EqualMass
namespace DimTwoInertial

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs

/-- nonzero polynomials in the lift `t` of the transcendence basis `τ` are units of the
valuation ring. -/
lemma aeval_notMem_maximalIdeal {L : Type} [Field L] [Algebra ℂ L]
    (P : DimTwoDivisor.DivisorialPlace ℂ L) {τ : L} (hT : P.T = {τ}) {t : P.O}
    (ht : algebraMap P.O L t = τ) (q : Polynomial ℂ) (hq : q ≠ 0) :
    Polynomial.aeval t q ∉ IsLocalRing.maximalIdeal P.O := by
  have hinj : Function.Injective (algebraMap P.O L) := IsFractionRing.injective P.O L
  have hτT : τ ∈ P.T := by rw [hT]; rfl
  have htr : Transcendental ℂ τ := P.hbasis.1.transcendental ⟨τ, Set.mem_insert_of_mem _ hτT⟩
  have haev : algebraMap P.O L (Polynomial.aeval t q) = Polynomial.aeval τ q := by
    rw [← ht, Polynomial.aeval_algebraMap_apply]
  have hne : Polynomial.aeval τ q ≠ 0 := fun h => hq ((transcendental_iff.mp htr) q h)
  have hmem : Polynomial.aeval τ q ∈ IntermediateField.adjoin ℂ P.T := by
    rw [hT]
    exact IntermediateField.algebra_adjoin_le_adjoin ℂ {τ}
      (Polynomial.aeval_mem_adjoin_singleton ℂ τ)
  obtain ⟨w, hw, hwe⟩ := P.hT_units _ hmem hne
  have : Polynomial.aeval t q = w := hinj (haev.trans hwe.symm)
  rw [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  exact hw

set_option maxHeartbeats 1600000 in
/-- auxiliary form of `exists_tangentInertialModel_lead` for a finitely generated model. -/
theorem exists_tangentInertialModel_lead_aux (N : DimTwoSurfaceModel)
    (hfg : IntermediateField.adjoin ℂ (Set.range N.x) = ⊤)
    (P : DimTwoDivisor.DivisorialPlace ℂ N.L) {τ : N.L} (hT : P.T = {τ})
    (hX : DimTwoDivisor.IsTangential P.O N.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O N.L y = N.Z e) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) N.D,
      (∀ g, FB.d g = laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (N.r e)) ∧ T.U = (N.U0 : ℂ) ∧ Nonempty (LeadData T) := by
  classical
  let Ω : Subring N.L := (algebraMap P.O N.L).range
  have hconst : ∀ c : ℂ, algebraMap ℂ N.L c ∈ Ω := fun c =>
    ⟨algebraMap ℂ P.O c, (IsScalarTower.algebraMap_apply ℂ P.O N.L c).symm⟩
  have hic : ∀ x y : N.L, x + y ∈ Ω → x * y ∈ Ω → x ∈ Ω := by
    intro x y hs hp
    by_cases hx : x = 0
    · rw [hx]; exact Ω.zero_mem
    rcases ValuationRing.isInteger_or_isInteger P.O x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, ha⟩
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨p, hp⟩ := hp
      refine ⟨s - p * a, ?_⟩
      rw [map_sub, map_mul, hs, hp, ha]
      field_simp
      ring
  -- a reference edge of unit length
  obtain ⟨e0, u, hy⟩ : ∃ (e0 : Fin 6) (u : P.Oˣ), algebraMap P.O N.L u = N.Z e0 := by
    by_contra hcon
    choose y hy using hfin
    have hm : ∀ e, y e ∈ IsLocalRing.maximalIdeal P.O := by
      intro e
      by_contra h
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h
      obtain ⟨u, hu⟩ := h
      exact hcon ⟨e, u, by rw [hu]; exact hy e⟩
    have h4 : (∑ e, y e) = 4 := by
      apply IsFractionRing.injective P.O N.L
      rw [map_sum, map_ofNat]
      simp only [hy]
      exact N.hZ_sum
    have h4m : (4 : P.O) ∈ IsLocalRing.maximalIdeal P.O := by
      rw [← h4]; exact Ideal.sum_mem _ fun e _ => hm e
    have h4u : IsUnit (4 : P.O) := by
      have h : (4 : P.O) = algebraMap ℂ P.O 4 := (map_ofNat _ 4).symm
      rw [h]
      exact (isUnit_iff_ne_zero.mpr (by norm_num)).map _
    exact (IsLocalRing.mem_maximalIdeal _).mp h4m h4u
  have hr0 : N.r e0 ∈ Ω := by
    have h1 : algebraMap P.O N.L u * N.r e0 ^ 2 = 1 := by rw [hy]; exact N.hZr_inv e0
    have h2 : algebraMap P.O N.L u * algebraMap P.O N.L ((u⁻¹ : P.Oˣ) : P.O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 : N.r e0 ^ 2 = algebraMap P.O N.L ((u⁻¹ : P.Oˣ) : P.O) :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
    refine hic (N.r e0) (-N.r e0) (by rw [add_neg_cancel]; exact Ω.zero_mem) ?_
    have h : N.r e0 * -N.r e0 = -(N.r e0 ^ 2) := by ring
    rw [h, h3]
    exact Ω.neg_mem ⟨_, rfl⟩
  have hfr := frame_mem N Ω hconst hic (fun e => hfin e) e0 hr0
  have hu := uPl_mul_uMi N e0
  choose α hα using fun k => (hfr k).1
  choose β hβ using fun k => (hfr k).2
  -- the lift of the transcendence basis of the residue field
  obtain ⟨t, ht, -, htalg⟩ := DivisorialPlace_residue_isAlgebraic P hT
  -- the regular flow box, kept definitional
  obtain ⟨FD, hS⟩ := exists_flowBoxData_with P
    ⟨Set.range N.x, Set.finite_range _, hfg⟩ hT hX (univ.image α ∪ univ.image β ∪ {t})
  have htB : t ∈ FD.B := hS t (Finset.mem_union_right _ (Finset.mem_singleton_self t))
  have hreg : ∀ s ∈ univ.image α ∪ univ.image β, ∃ g : PowerSeries (PowerSeries ℂ),
      FD.emb (algebraMap P.O N.L s) = J ℂ g := fun s hs =>
    ⟨_, (FD.emb_coe ⟨s, hS s (Finset.mem_union_left _ hs)⟩).trans (FD.embB_apply _)⟩
  obtain ⟨FB, hFB⟩ : ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) N.D, FB = FD.box := ⟨_, rfl⟩
  have hd : ∀ g, FB.d g = laurentDeriv ℂ g := by rw [hFB]; exact fun g => FD.box_d g
  have hξ : FB.ξ = HahnSeries.single 1 1 := by rw [hFB]; rfl
  have hκ : FB.κ = ⊥ := by rw [hFB]; rfl
  have hord : ∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
      (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ) := by
    rw [hFB]; exact FD.emb_orderTop
  have hreg : ∀ s ∈ univ.image α ∪ univ.image β, ∃ g : PowerSeries (PowerSeries ℂ),
      FB.emb (algebraMap P.O N.L s) = J ℂ g := by rw [hFB]; exact hreg
  choose ρP hρP using fun k => hreg (α k)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ k)))
  choose ρM hρM using fun k => hreg (β k)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ k)))
  simp only [hα] at hρP
  simp only [hβ] at hρM
  have hXc : ∀ f : N.L, coefDeriv ℂ (FB.emb f) =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (N.D f) := by
    intro f
    have hz : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single (-FB.m) (1 : LaurentSeries ℂ) = 1 := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
    rw [← serD_eq_coefDeriv FB.toFlowCoeff hd, FB.emb_X_eq]
    linear_combination (-serD FB.d (FB.emb f)) * hz
  have dP : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      FB.emb (N.D (uMi N e0 * pPlus N k)) =
        J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρP k)) := fun k => by
    rw [← hXc, hρP, coefDeriv_J]
  have dM : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      FB.emb (N.D (uPl N e0 * pMinus N k)) =
        J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := fun k => by
    rw [← hXc, hρM, coefDeriv_J]
  -- angular and kinetic forms are regular
  have hA : HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (AX N (uPl N e0) (uMi N e0)) =
      J ℂ (∑ k, (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
        ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) := by
    have ht : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        FB.emb (uMi N e0 * pPlus N k * N.D (uPl N e0 * pMinus N k) -
          uPl N e0 * pMinus N k * N.D (uMi N e0 * pPlus N k)) =
        J ℂ (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
          ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k)) := by
      intro k
      rw [map_sub (J ℂ), map_mul (J ℂ), map_mul (J ℂ), ← dP, ← dM, ← hρP, ← hρM, map_sub,
        map_mul FB.emb (uMi N e0 * pPlus N k), map_mul FB.emb (uPl N e0 * pMinus N k)]
      ring
    unfold AX
    simp only [Fin.sum_univ_four, map_add]
    rw [← ht 0, ← ht 1, ← ht 2, ← ht 3]
    ring
  have hK : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (KX N (uPl N e0) (uMi N e0)) =
      J ℂ (∑ k, PowerSeries.derivative (R := PowerSeries ℂ) (ρP k) *
        PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := by
    have ht : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        FB.emb (N.D (uMi N e0 * pPlus N k) * N.D (uPl N e0 * pMinus N k)) =
        J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρP k) *
          PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := by
      intro k
      rw [map_mul (J ℂ), ← dP, ← dM, map_mul]
      ring
    unfold KX
    simp only [Fin.sum_univ_four, map_add]
    rw [← ht 0, ← ht 1, ← ht 2, ← ht 3]
    ring
  -- Sundman: `0 ≤ m`
  have hm : 0 ≤ FB.m := by
    by_contra hneg
    rw [not_le] at hneg
    have hS := congrArg FB.emb (sundman N hu)
    simp only [map_add, map_sub, map_div₀, map_pow, map_ofNat, FB.emb_const] at hS
    have hJ : J ℂ (4 * (∑ k, PowerSeries.derivative (R := PowerSeries ℂ) (ρP k) *
          PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) +
        (∑ k, (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
          ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) ^ 2) =
        HahnSeries.single (FB.m + FB.m) (1 : LaurentSeries ℂ) *
          (4 * (HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.U0 : ℂ)) -
            HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.L0 : ℂ)) ^ 2)) := by
      have hzz : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
          HahnSeries.single FB.m (1 : LaurentSeries ℂ) =
          HahnSeries.single (FB.m + FB.m) (1 : LaurentSeries ℂ) := by
        rw [HahnSeries.single_mul_single, one_mul]
      rw [map_add, map_mul, map_pow, map_ofNat, ← hA, ← hK, ← hzz]
      linear_combination (4 * HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single FB.m (1 : LaurentSeries ℂ)) * hS
    have h1 := congrArg (fun x => x.coeff (0 + (FB.m + FB.m))) hJ
    simp only [HahnSeries.coeff_single_mul_add, one_mul] at h1
    rw [J_coeff_neg ℂ _ (by omega)] at h1
    have h2 : (4 * (HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.U0 : ℂ)) -
          HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.L0 : ℂ)) ^ 2) :
        LaurentSeries (LaurentSeries ℂ)) =
        HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (4 * ((N.U0 : ℂ) - (N.L0 : ℂ) ^ 2))) := by
      simp only [map_mul, map_sub, map_pow, map_ofNat]
    rw [h2, HahnSeries.C_apply, HahnSeries.coeff_single_same] at h1
    have h3 : (4 * ((N.U0 : ℂ) - (N.L0 : ℂ) ^ 2)) = 0 :=
      (algebraMap ℂ (LaurentSeries ℂ)).injective (by rw [← h1, map_zero])
    have h4 : ((N.U0 - N.L0 ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast N.hUL_pos.ne'
    apply h4
    push_cast
    linear_combination (1 / 4 : ℂ) * h3
  -- the angular speed is regular
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = FB.m := ⟨FB.m.toNat, Int.toNat_of_nonneg hm⟩
  have hzn : J ℂ ((PowerSeries.C PowerSeries.X) ^ n) =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) := by
    rw [map_pow, J_C_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, hn]
  have hW : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      FB.emb (iOm N (uPl N e0) (uMi N e0)) =
      J ℂ (PowerSeries.C (PowerSeries.C (1 / 2 : ℂ)) *
          (∑ k, (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
            ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) +
        (PowerSeries.C PowerSeries.X) ^ n *
          PowerSeries.C (PowerSeries.C (Complex.I * (N.L0 : ℂ)))) := by
    have h : iOm N (uPl N e0) (uMi N e0) =
        algebraMap ℂ N.L (1 / 2) * AX N (uPl N e0) (uMi N e0) +
          algebraMap ℂ N.L (Complex.I * (N.L0 : ℂ)) := by
      have h := ang_rel N hu
      unfold iC at h
      rw [map_mul, map_div₀, map_one, map_ofNat]
      linear_combination (1 / 2 : N.L) * h
    rw [h, map_add, map_mul, map_add, map_mul (J ℂ), map_mul (J ℂ), J_C_C, J_C_C, hzn, ← hA,
      FB.emb_const, FB.emb_const, algebraMap_laurent, algebraMap_laurent]
    ring
  -- the gauge
  obtain ⟨E, Ei, hE, hEr, hEir, hEd⟩ := exists_gauge ℂ
    (PowerSeries.C (PowerSeries.C (1 / 2 : ℂ)) *
        (∑ k, (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
          ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) +
      (PowerSeries.C PowerSeries.X) ^ n *
        PowerSeries.C (PowerSeries.C (Complex.I * (N.L0 : ℂ))))
  have hEd' : serD FB.d E =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (iOm N (uPl N e0) (uMi N e0)) * E := by
    rw [serD_eq_coefDeriv FB.toFlowCoeff hd, hEd, hW]
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_model_of_gauge N FB hu
    (fun k => by rw [hρP]; exact J_orderTop_nonneg ℂ _)
    (fun k => by rw [hρM]; exact J_orderTop_nonneg ℂ _) hE hEr hEir hEd'
  refine ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, hT2, ?_⟩
  -- leading data
  have hemb : FB.emb = FD.emb := by rw [hFB]; rfl
  have hmm : FB.m = FD.m := by rw [hFB]; rfl
  have hlead : ∀ (f : N.L) (n : ℤ), (∀ k < n, (FB.emb f).coeff k = 0) →
      ∃ g ∈ FD.resField, (FB.emb f).coeff n = FD.vL ^ n * g := by
    rw [hemb]; exact FD.lead_emb
  have hee : E.coeff 0 * Ei.coeff 0 = 1 := by
    rw [← coeff_zero_mul_of_reg hEr hEir, hE]
    simp
  have he0 : E.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hee
  have hei0 : Ei.coeff 0 ≠ 0 := right_ne_zero_of_mul_eq_one hee
  have hei : Ei.coeff 0 = (E.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hee
  have hθv : FD.thetaL * FD.vL ^ FB.m ∈ FD.resField := by
    rw [hmm]; exact FD.thetaL_mul_vL_zpow_mem
  refine ⟨{
    κ := FD.resField
    θ := FD.thetaL
    v := FD.vL
    e := E.coeff 0
    hθ := FD.thetaL_ne_zero
    hv := FD.vL_ne_zero
    he := he0
    κ_alg := FD.resField_alg ⟨t, htB⟩
      (fun q hq => by
        have h1 : ((Polynomial.aeval (⟨t, htB⟩ : FD.B) q : FD.B) : P.O) = Polynomial.aeval t q :=
          (Polynomial.aeval_algHom_apply FD.B.val (⟨t, htB⟩ : FD.B) q).symm
        rw [h1]
        exact aeval_notMem_maximalIdeal P hT ht q hq)
      (fun b => by
        obtain ⟨p, hp, -, hmem⟩ := htalg (b : P.O)
        exact ⟨p, hp, hmem⟩)
    κ_d := fun x hx => by
      obtain ⟨g, hg, h⟩ := FD.resField_d x hx
      exact ⟨g, hg, (hd x).trans h⟩
    θ_v := hθv
    e_d := by
      have hc := congrArg (fun x => x.coeff 0) hEd'
      simp only [coeff_serD] at hc
      rw [hW, coeff_zero_mul_of_reg (J_orderTop_nonneg ℂ _) hEr] at hc
      have hlow : ∀ k < -FB.m, (FB.emb (iOm N (uPl N e0) (uMi N e0))).coeff k = 0 := by
        intro k hk
        have h1 := congrArg (fun x => x.coeff (k + FB.m)) hW
        simp only [HahnSeries.coeff_single_mul_add, one_mul] at h1
        rw [h1]
        exact J_coeff_neg ℂ _ (by omega)
      obtain ⟨g, hg, hgc⟩ := hlead _ _ hlow
      have h2 := congrArg (fun x => x.coeff (-FB.m + FB.m)) hW
      simp only [HahnSeries.coeff_single_mul_add, one_mul] at h2
      rw [neg_add_cancel] at h2
      refine ⟨g * (FD.thetaL * FD.vL ^ FB.m)⁻¹, mul_mem hg (inv_mem hθv), ?_⟩
      have hd0 : FB.d (E.coeff 0) = FD.vL ^ (-FB.m) * g * E.coeff 0 := by
        rw [← hgc, h2]; exact hc
      rw [hd0, zpow_neg]
      have hv0 : FD.vL ^ FB.m ≠ 0 := zpow_ne_zero _ FD.vL_ne_zero
      have hθ0 := FD.thetaL_ne_zero
      field_simp
    lead_p := fun i j n hlow => by
      have hpe : T.p i - T.p j = E * FB.emb (uMi N e0 * (pPlus N i - pPlus N j)) := by
        rw [hT3, hT3, mul_sub, map_sub, mul_sub]
      rw [hpe] at hlow ⊢
      obtain ⟨hl, hc⟩ := coeff_unit_mul hEr he0 hlow
      obtain ⟨g, hg, hgc⟩ := hlead _ _ hl
      exact ⟨g, hg, by rw [hc, hgc]; ring⟩
    lead_q := fun i j n hlow => by
      have hqe : T.q i - T.q j = Ei * FB.emb (uPl N e0 * (pMinus N i - pMinus N j)) := by
        rw [hT4, hT4, mul_sub, map_sub, mul_sub]
      rw [hqe] at hlow ⊢
      obtain ⟨hl, hc⟩ := coeff_unit_mul hEir hei0 hlow
      obtain ⟨g, hg, hgc⟩ := hlead _ _ hl
      exact ⟨g, hg, by rw [hc, hgc, hei]; ring⟩
    lead_rr := fun a n hlow => by
      rw [hT1] at hlow ⊢
      exact hlead _ _ hlow }⟩

/-- **Inertial model with leading-coefficient data (producer form).** At a tangential divisorial
place of the core phase field of a surface model with finite shape: a flow box with the order
clause, `d = ∂_ξ`, `0 ≤ m`, an inertial model on it with `rr = emb r`, `U = U0`, and
`LeadData` for it. -/
theorem exists_tangentInertialModel_lead (M : DimTwoSurfaceModel)
    (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L)
    (hX : DimTwoDivisor.IsTangential P.O M.core.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O M.core.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) ∧ T.U = (M.U0 : ℂ) ∧ Nonempty (LeadData T) := by
  obtain ⟨τ, hT⟩ := M.divisorialPlace_T_singleton P
  exact exists_tangentInertialModel_lead_aux M.core M.core_fg P hT hX hfin

end DimTwoInertial
end Saari.EqualMass
