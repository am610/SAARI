import Saari.EqualMassDimTwo.TangentInertialFrame
import Saari.EqualMassDimTwo.TangentInertialBox
import Saari.EqualMassDimTwo.TangentSeriesModel

/-!
# Equal-Mass (`no_dim_two`): the inertial model of the concrete flow box (`0 sorry`)

Bridge B1 between the concrete flow box (`Saari.EqualMassDimTwo.FlowBox*`) and the abstract
`TangentInertialModel` of `Saari.EqualMassDimTwo.TangentSeries` (TeX Section 4.3, `sec:d2-tangent-binaries`).

* `raccP`, `raccM`: covariant Newton equations of the reoriented frame;
* `exists_model_of_gauge`: a `TangentInertialModel` from any tangential flow box of a surface
  model, a regular reoriented frame and a rotation gauge `∂_ξ E = z^m (i ω_r) E`;
* `exists_tangentInertialModel`: at a tangential divisorial place of the core phase field with
  finite shape (all squared distances regular), a flow box with `0 ≤ m` and a
  `TangentInertialModel` with `rr e = emb (r e)`;
* `exists_flowBox_masks`: the hypotheses `hU`, `hzero`, `hP`, `hM` of `no_complementary_pole` for
  the real model.
-/

namespace Saari.EqualMass
namespace DimTwoInertial

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs

section Racc

variable (M : DimTwoSurfaceModel) {uP uM : M.L}

lemma raccP (hu : uP * uM = 1) (k : Fin 4) :
    M.D (uM * vPlus M k) + iOm M uP uM * (uM * vPlus M k) =
      uM * ∑ j ∈ univ.erase k, M.r (edgeOfPair k j) ^ 3 * (pPlus M j - pPlus M k) := by
  have h := hu_D M hu
  rw [← D_vPlus_eq, Derivation.leibniz]
  simp only [smul_eq_mul, iOm]
  linear_combination (vPlus M k * uM) * h - vPlus M k * M.D uM * hu

lemma raccM (hu : uP * uM = 1) (k : Fin 4) :
    M.D (uP * vMinus M k) - iOm M uP uM * (uP * vMinus M k) =
      uP * ∑ j ∈ univ.erase k, M.r (edgeOfPair k j) ^ 3 * (pMinus M j - pMinus M k) := by
  rw [← D_vMinus_eq, Derivation.leibniz]
  simp only [smul_eq_mul, iOm]
  linear_combination (-vMinus M k * M.D uP) * hu

end Racc

/-- image of a force sum. -/
lemma emb_force {L R : Type*} [Field L] [CommRing R] (φ : L →+* R) (u : L) (ρ : Fin 4 → L)
    (f : Fin 4 → L) (i : Fin 4) :
    φ (u * ∑ j ∈ univ.erase i, ρ j * (f j - f i)) =
      ∑ j ∈ univ.erase i, φ (ρ j) * (φ (u * f j) - φ (u * f i)) := by
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, ← map_mul]
  congr 1
  ring

/-- `gauge_newton` for a map satisfying the Leibniz rule. -/
lemma gauge_newton' {R : Type*} [CommRing R] (D : R → R)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) {E w p v f : R}
    (hE : D E = w * E) (hv : v = D p + w * p) (ha : D v + w * v = f) :
    D (D (E * p)) = E * f := by
  have h1 : D (E * p) = E * v := by
    rw [hmul, hE, hv]; ring
  rw [h1, hmul, hE, ← ha]; ring

/-- **Inertial model from a rotation gauge.** -/
theorem exists_model_of_gauge {F : Type*} [Field F] [Algebra ℂ F] (M : DimTwoSurfaceModel)
    (FB : TangentFlowBox ℂ F M.D) {uP uM : M.L} (hu : uP * uM = 1)
    (hRP : ∀ k, 0 ≤ (FB.emb (uM * pPlus M k)).orderTop)
    (hRM : ∀ k, 0 ≤ (FB.emb (uP * pMinus M k)).orderTop)
    {E Ei : LaurentSeries F} (hE : E * Ei = 1) (hEr : 0 ≤ E.orderTop) (hEir : 0 ≤ Ei.orderTop)
    (hEd : serD FB.d E = HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * E) :
    ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
      (∀ e, T.rr e = FB.emb (M.r e)) ∧ T.U = (M.U0 : ℂ) ∧
      (∀ i, T.p i = E * FB.emb (uM * pPlus M i)) ∧
      (∀ i, T.q i = Ei * FB.emb (uP * pMinus M i)) := by
  have hz : HahnSeries.single FB.m (1 : F) * HahnSeries.single (-FB.m) (1 : F) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  have hzz : HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) =
      HahnSeries.single (2 * FB.m) (1 : F) := by
    rw [HahnSeries.single_mul_single, one_mul, two_mul]
  have hXz : ∀ f : M.L, serD FB.d (FB.emb f) =
      HahnSeries.single FB.m (1 : F) * FB.emb (M.D f) := by
    intro f
    rw [FB.emb_X_eq]
    linear_combination (-serD FB.d (FB.emb f)) * hz
  have hEid : serD FB.d Ei =
      -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) * Ei := by
    have h0 := congrArg (serD FB.d) hE
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h0
    simp only [smul_eq_mul] at h0
    linear_combination Ei * h0 - serD FB.d Ei * hE - Ei ^ 2 * hEd -
      HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * Ei * hE
  have hleib : ∀ a b : LaurentSeries F,
      serD FB.d (a * b) = a * serD FB.d b + b * serD FB.d a := by
    intro a b
    rw [Derivation.leibniz]; rfl
  -- the two Newton equations
  have hNp : ∀ i, serD FB.d (serD FB.d (E * FB.emb (uM * pPlus M i))) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase i,
        FB.emb (M.r (edgeOfPair i j)) ^ 3 *
          (E * FB.emb (uM * pPlus M j) - E * FB.emb (uM * pPlus M i)) := by
    intro i
    have hv : HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i) =
        serD FB.d (FB.emb (uM * pPlus M i)) +
          HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) * FB.emb (uM * pPlus M i) := by
      have h := congrArg FB.emb (rvelP M hu i)
      rw [map_add, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [hXz]
      linear_combination HahnSeries.single FB.m (1 : F) * h
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i)) +
        HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM) *
          (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus M i)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uM * ∑ j ∈ univ.erase i,
            M.r (edgeOfPair i j) ^ 3 * (pPlus M j - pPlus M i)) := by
      have h := congrArg FB.emb (raccP M hu i)
      rw [map_add, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [serD_single_mul, hXz]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have hg := gauge_newton' (serD FB.d) hleib hEd hv ha
    rw [hg, hzz, emb_force]
    simp only [map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hNq : ∀ i, serD FB.d (serD FB.d (Ei * FB.emb (uP * pMinus M i))) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase i,
        FB.emb (M.r (edgeOfPair i j)) ^ 3 *
          (Ei * FB.emb (uP * pMinus M j) - Ei * FB.emb (uP * pMinus M i)) := by
    intro i
    have hv : HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i) =
        serD FB.d (FB.emb (uP * pMinus M i)) +
          -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) *
            FB.emb (uP * pMinus M i) := by
      have h := congrArg FB.emb (rvelM M hu i)
      rw [map_sub, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [hXz]
      linear_combination HahnSeries.single FB.m (1 : F) * h
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i)) +
        -(HahnSeries.single FB.m (1 : F) * FB.emb (iOm M uP uM)) *
          (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus M i)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uP * ∑ j ∈ univ.erase i,
            M.r (edgeOfPair i j) ^ 3 * (pMinus M j - pMinus M i)) := by
      have h := congrArg FB.emb (raccM M hu i)
      rw [map_sub, map_mul (f := FB.emb) (iOm M uP uM)] at h
      rw [serD_single_mul, hXz]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have hg := gauge_newton' (serD FB.d) hleib hEid hv ha
    rw [hg, hzz, emb_force]
    simp only [map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hprod : ∀ a b : M.L, E * FB.emb (uM * a) * (Ei * FB.emb (uP * b)) = FB.emb (a * b) := by
    intro a b
    have h1 : FB.emb (uM * a) * FB.emb (uP * b) = FB.emb (a * b) := by
      rw [← map_mul]
      congr 1
      linear_combination (a * b) * hu
    linear_combination (FB.emb (uM * a) * FB.emb (uP * b)) * hE + h1
  refine ⟨{
    p := fun i => E * FB.emb (uM * pPlus M i)
    q := fun i => Ei * FB.emb (uP * pMinus M i)
    rr := fun e => FB.emb (M.r e)
    U := (M.U0 : ℂ)
    hp_reg := fun i => orderTop_mul_nonneg hEr (hRP i)
    hq_reg := fun i => orderTop_mul_nonneg hEir (hRM i)
    hp_sum := by
      rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_pPlus, mul_zero, map_zero, mul_zero]
    hq_sum := by
      rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_pMinus, mul_zero, map_zero, mul_zero]
    hinertia := by
      simp only [hprod]
      rw [← map_sum, sum_pPlus_mul_pMinus, map_one]
    hZr := fun e => by
      have h1 : (E * FB.emb (uM * pPlus M (sqDistPair e).2) -
            E * FB.emb (uM * pPlus M (sqDistPair e).1)) *
          (Ei * FB.emb (uP * pMinus M (sqDistPair e).2) -
            Ei * FB.emb (uP * pMinus M (sqDistPair e).1)) =
          FB.emb ((pPlus M (sqDistPair e).2 - pPlus M (sqDistPair e).1) *
            (pMinus M (sqDistPair e).2 - pMinus M (sqDistPair e).1)) := by
        have h := hprod (pPlus M (sqDistPair e).2 - pPlus M (sqDistPair e).1)
          (pMinus M (sqDistPair e).2 - pMinus M (sqDistPair e).1)
        rw [mul_sub, mul_sub, map_sub, map_sub] at h
        linear_combination h
      rw [h1, ← Z_eq, ← map_pow, ← map_mul, mul_comm, M.hZr_inv, map_one]
    hU := by
      rw [← map_sum, M.hr_sum, FB.emb_const]
    hNp := hNp
    hNq := hNq }, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- auxiliary form of `exists_tangentInertialModel` for a finitely generated model. -/
theorem exists_tangentInertialModel_aux (N : DimTwoSurfaceModel)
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
        (∀ e, T.rr e = FB.emb (N.r e)) ∧ T.U = (N.U0 : ℂ) := by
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
  -- the regular flow box
  obtain ⟨FB, hd, hξ, hκ, hord, hreg⟩ := exists_tangentFlowBox_reg P
    ⟨Set.range N.x, Set.finite_range _, hfg⟩ hT hX (univ.image α ∪ univ.image β)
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
  obtain ⟨T, hT1, hT2, -, -⟩ := exists_model_of_gauge N FB hu
    (fun k => by rw [hρP]; exact J_orderTop_nonneg ℂ _)
    (fun k => by rw [hρM]; exact J_orderTop_nonneg ℂ _) hE hEr hEir hEd'
  exact ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, hT2⟩

/-- **Bridge B1: the inertial model of the concrete flow box.** At a tangential divisorial place of
the core phase field `ℂ(x)` of a surface model at which all squared distances are regular (finite
shape; this is necessary for the conclusion), the flow box can be chosen so that the reoriented
circular frame has no pole in `ξ`; then `0 ≤ m`, the rotation gauge exists in `ℂ((ξ))((z))`, and the
inertial components form a `TangentInertialModel` with `rr e = emb (r e)`. -/
theorem exists_tangentInertialModel (M : DimTwoSurfaceModel)
    (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L)
    (hX : DimTwoDivisor.IsTangential P.O M.core.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D,
      (∀ g, FB.d g = laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O M.core.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      0 ≤ FB.m ∧
      ∃ T : TangentInertialModel FB.toFlowCoeff FB.m,
        (∀ e, T.rr e = FB.emb (M.core.r e)) ∧ T.U = (M.U0 : ℂ) := by
  obtain ⟨τ, hT⟩ := M.divisorialPlace_T_singleton P
  exact exists_tangentInertialModel_aux M.core M.core_fg P hT hX hfin

/-- **`hU`, `hzero`, `hP`, `hM` of `no_complementary_pole` for the real model.** With
`r := fun e => (M.core.r e)⁻¹` (the distances) and `U := M.U0`. -/
theorem exists_flowBox_masks (M : DimTwoSurfaceModel)
    (P : DimTwoDivisor.DivisorialPlace ℂ M.core.L)
    (hX : DimTwoDivisor.IsTangential P.O M.core.D)
    (hfin : ∀ e, ∃ y : P.O, algebraMap P.O M.core.L y = M.core.Z e) :
    ∃ (FB : TangentFlowBox ℂ (LaurentSeries ℂ) M.core.D) (Pc Mc : Fin 4 → LaurentSeries ℂ),
      (∀ g, FB.d g = laurentDeriv ℂ g) ∧ FB.ξ = HahnSeries.single 1 1 ∧ FB.κ = ⊥ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O M.core.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      0 ≤ FB.m ∧
      (∑ e, ((M.core.r e)⁻¹)⁻¹ = algebraMap ℂ M.core.L (M.U0 : ℂ)) ∧
      (∀ e, (FB.emb ((M.core.r e)⁻¹)⁻¹).orderTop < 0 ↔
        (@eqMask _ (Classical.decEq _) Pc e || @eqMask _ (Classical.decEq _) Mc e) = true) ∧
      2 ≤ (@Finset.image _ _ (Classical.decEq _) Pc univ).card ∧
      2 ≤ (@Finset.image _ _ (Classical.decEq _) Mc univ).card ∧
      (∑ i, Pc i = 0) ∧ (∑ i, Mc i = 0) ∧ (∑ i, Pc i * Mc i = 1) := by
  classical
  obtain ⟨FB, hd, hξ, hκ, hord, hm, T, hT1, -⟩ := exists_tangentInertialModel M P hX hfin
  refine ⟨FB, T.Pc, T.Mc, hd, hξ, hκ, hord, hm, ?_, ?_, ?_, ?_, T.sum_Pc, T.sum_Mc,
    T.sum_Pc_mul_Mc⟩
  · simp only [inv_inv]
    exact M.core.hr_sum
  · intro e
    rw [inv_inv, ← hT1]
    convert T.pole_iff e
  · convert T.two_le_card_image_Pc
  · convert T.two_le_card_image_Mc

end DimTwoInertial
end Saari.EqualMass
