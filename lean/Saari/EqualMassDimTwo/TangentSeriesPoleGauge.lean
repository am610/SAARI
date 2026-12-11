import Saari.EqualMassDimTwo.TangentSeriesPoleBox
import Saari.EqualMassDimTwo.TangentSeriesPoleModel

/-!
# Equal-Mass (`no_dim_two`, D2.6): pole model of the concrete flow box (`0 sorry`)

`exists_poleModel_of_frame`: at a tangential divisorial place of a surface model, for ANY
reoriented frame `uP * uM = 1` whose two columns have poles of order at most `n` and whose angular
and kinetic forms are regular in every flow box computing the valuation (no finiteness of the shape
is assumed), there is a flow box `ℂ((ξ))((z))` with `0 ≤ m`, a rotation gauge and the corresponding
`TangentPoleModel` with `rr e = emb (r e)`.
-/

namespace Saari.EqualMass
namespace DimTwoInertial

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs

/-- instance search does not find this through the nested Hahn-series structure. -/
local instance instIsRightCancelAddLaurent2 :
    IsRightCancelAdd (LaurentSeries (LaurentSeries ℂ)) :=
  @AddRightCancelSemigroup.toIsRightCancelAdd _
    (inferInstance : AddRightCancelSemigroup (LaurentSeries (LaurentSeries ℂ)))

set_option maxHeartbeats 800000 in
/-- **Producer of `TangentPoleModel` (infinite shape allowed).** -/
theorem exists_poleModel_of_frame (N : DimTwoSurfaceModel)
    (hfg : IntermediateField.adjoin ℂ (Set.range N.x) = ⊤)
    (P : DimTwoDivisor.DivisorialPlace ℂ N.L) {τ : N.L} (hT : P.T = {τ})
    (hX : DimTwoDivisor.IsTangential P.O N.D) {uP uM : N.L} (hu : uP * uM = 1) (n : ℕ)
    (hx : ∀ ϖ : P.O, Irreducible ϖ → ∀ k, ∃ y : P.O,
      algebraMap P.O N.L y = algebraMap P.O N.L ϖ ^ n * (uM * pPlus N k))
    (hy : ∀ ϖ : P.O, Irreducible ϖ → ∀ k, ∃ y : P.O,
      algebraMap P.O N.L y = algebraMap P.O N.L ϖ ^ n * (uP * pMinus N k))
    (hreg : ∀ FB : TangentFlowBox ℂ (LaurentSeries ℂ) N.D,
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) →
      0 ≤ (HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (AX N uP uM)).orderTop ∧
      0 ≤ (HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (KX N uP uM)).orderTop) :
    ∃ FB : TangentFlowBox ℂ (LaurentSeries ℂ) N.D,
      FB.toFlowCoeff = laurentFlowCoeff ℂ ∧
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) ∧
      0 ≤ FB.m ∧
      ∃ (T : TangentPoleModel FB.toFlowCoeff FB.m) (E Ei : LaurentSeries (LaurentSeries ℂ)),
        (∀ e, T.rr e = FB.emb (N.r e)) ∧ T.U = (N.U0 : ℂ) ∧
        T.Lam = -2 * Complex.I * (N.L0 : ℂ) ∧
        E * Ei = 1 ∧ 0 ≤ E.orderTop ∧ 0 ≤ Ei.orderTop ∧
        (∀ i, T.p i = E * FB.emb (uM * pPlus N i)) ∧
        (∀ i, T.q i = Ei * FB.emb (uP * pMinus N i)) := by
  classical
  let S₃ : P.O → Finset P.O := fun ϖ =>
    univ.image (fun k : Fin 4 => Function.invFun (algebraMap P.O N.L)
      (algebraMap P.O N.L ϖ ^ n * (uM * pPlus N k))) ∪
    univ.image (fun k : Fin 4 => Function.invFun (algebraMap P.O N.L)
      (algebraMap P.O N.L ϖ ^ n * (uP * pMinus N k)))
  obtain ⟨ϖ, FB, hirr, hFB, hord, ⟨g, gi, hg, hϖ⟩, hreg'⟩ := exists_tangentFlowBox_unif P
    ⟨Set.range N.x, Set.finite_range _, hfg⟩ hT hX S₃
  have hd : ∀ f, FB.d f = laurentDeriv ℂ f := by
    intro f
    have h : FB.toFlowCoeff.d f = (laurentFlowCoeff ℂ).d f := by rw [hFB]
    exact h.trans (laurentFlowCoeff_d f)
  choose ρP0 hρP0 using fun k => hreg' _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun k : Fin 4 => Function.invFun (algebraMap P.O N.L)
        (algebraMap P.O N.L ϖ ^ n * (uM * pPlus N k))) (Finset.mem_univ k)))
  choose ρM0 hρM0 using fun k => hreg' _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun k : Fin 4 => Function.invFun (algebraMap P.O N.L)
        (algebraMap P.O N.L ϖ ^ n * (uP * pMinus N k))) (Finset.mem_univ k)))
  obtain ⟨Zn, hZn⟩ : ∃ Zn : LaurentSeries (LaurentSeries ℂ),
      Zn = HahnSeries.single (n : ℤ) (1 : LaurentSeries ℂ) := ⟨_, rfl⟩
  obtain ⟨Zi, hZi⟩ : ∃ Zi : LaurentSeries (LaurentSeries ℂ),
      Zi = HahnSeries.single (-(n : ℤ)) (1 : LaurentSeries ℂ) := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2d⟩ : ∃ Z2 : LaurentSeries (LaurentSeries ℂ),
      Z2 = HahnSeries.single ((2 * n : ℕ) : ℤ) (1 : LaurentSeries ℂ) := ⟨_, rfl⟩
  have hZZ : Zn * Zi = 1 := by
    rw [hZn, hZi, HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  have hZ2 : Z2 * (Zi * Zi) = 1 := by
    have e : ((2 * n : ℕ) : ℤ) + (-(n : ℤ) + -(n : ℤ)) = 0 := by push_cast; ring
    rw [hZ2d, hZi, HahnSeries.single_mul_single, HahnSeries.single_mul_single, e, mul_one,
      mul_one]
    rfl
  have hZ2J : Z2 = J ℂ ((PowerSeries.C PowerSeries.X) ^ (2 * n)) := by
    rw [hZ2d, map_pow, J_C_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hs : (HahnSeries.single 1 1 : LaurentSeries (LaurentSeries ℂ)) ^ n = Zn := by
    rw [hZn, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hgn : J ℂ g ^ n * J ℂ gi ^ n = 1 := by
    rw [← mul_pow, ← map_mul, hg, map_one, one_pow]
  have hcol : ∀ (v : N.L) (ρ : PowerSeries (PowerSeries ℂ)),
      (∃ y : P.O, algebraMap P.O N.L y = algebraMap P.O N.L ϖ ^ n * v) →
      FB.emb (algebraMap P.O N.L (Function.invFun (algebraMap P.O N.L)
        (algebraMap P.O N.L ϖ ^ n * v))) = J ℂ ρ → FB.emb v = Zi * J ℂ (gi ^ n * ρ) := by
    intro v ρ hex h
    rw [Function.invFun_eq hex, map_mul, map_pow, hϖ, mul_pow, hs] at h
    rw [map_mul, map_pow, ← h]
    linear_combination (-(FB.emb v) * (J ℂ g ^ n * J ℂ gi ^ n)) * hZZ - FB.emb v * hgn
  have hρP : ∀ k, FB.emb (uM * pPlus N k) = Zi * J ℂ (gi ^ n * ρP0 k) :=
    fun k => hcol _ _ (hx ϖ hirr k) (hρP0 k)
  have hρM : ∀ k, FB.emb (uP * pMinus N k) = Zi * J ℂ (gi ^ n * ρM0 k) :=
    fun k => hcol _ _ (hy ϖ hirr k) (hρM0 k)
  obtain ⟨ρP, hρPd⟩ : ∃ ρP : Fin 4 → PowerSeries (PowerSeries ℂ), ρP = fun k => gi ^ n * ρP0 k :=
    ⟨_, rfl⟩
  obtain ⟨ρM, hρMd⟩ : ∃ ρM : Fin 4 → PowerSeries (PowerSeries ℂ), ρM = fun k => gi ^ n * ρM0 k :=
    ⟨_, rfl⟩
  replace hρP : ∀ k, FB.emb (uM * pPlus N k) = Zi * J ℂ (ρP k) := by rw [hρPd]; exact hρP
  replace hρM : ∀ k, FB.emb (uP * pMinus N k) = Zi * J ℂ (ρM k) := by rw [hρMd]; exact hρM
  have hXc : ∀ f : N.L, coefDeriv ℂ (FB.emb f) =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (N.D f) := by
    intro f
    have hz : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single (-FB.m) (1 : LaurentSeries ℂ) = 1 := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
    rw [← serD_eq_coefDeriv FB.toFlowCoeff hd, FB.emb_X_eq]
    linear_combination (-serD FB.d (FB.emb f)) * hz
  have hser : ∀ ρ : PowerSeries (PowerSeries ℂ), coefDeriv ℂ (Zi * J ℂ ρ) =
      Zi * J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) ρ) := by
    intro ρ
    rw [← serD_eq_coefDeriv FB.toFlowCoeff hd, hZi, serD_single_mul,
      serD_eq_coefDeriv FB.toFlowCoeff hd, coefDeriv_J]
  have dP : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      FB.emb (N.D (uM * pPlus N k)) =
        Zi * J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρP k)) := fun k => by
    rw [← hXc, hρP, hser]
  have dM : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      FB.emb (N.D (uP * pMinus N k)) =
        Zi * J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := fun k => by
    rw [← hXc, hρM, hser]
  -- angular and kinetic forms
  have hA : HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (AX N uP uM) =
      Zi * Zi * J ℂ (∑ k, (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
        ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) := by
    have ht : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        FB.emb (uM * pPlus N k * N.D (uP * pMinus N k) -
          uP * pMinus N k * N.D (uM * pPlus N k)) =
        Zi * Zi * J ℂ (ρP k * PowerSeries.derivative (R := PowerSeries ℂ) (ρM k) -
          ρM k * PowerSeries.derivative (R := PowerSeries ℂ) (ρP k)) := by
      intro k
      rw [map_sub (J ℂ), map_mul (J ℂ), map_mul (J ℂ), map_sub,
        map_mul FB.emb (uM * pPlus N k), map_mul FB.emb (uP * pMinus N k)]
      linear_combination
        (HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (N.D (uP * pMinus N k))) * hρP k +
        (Zi * J ℂ (ρP k)) * dM k -
        (HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (N.D (uM * pPlus N k))) * hρM k -
        (Zi * J ℂ (ρM k)) * dP k
    unfold AX
    rw [Fin.sum_univ_four, Fin.sum_univ_four, map_add, map_add, map_add, map_add (J ℂ),
      map_add (J ℂ), map_add (J ℂ)]
    linear_combination ht 0 + ht 1 + ht 2 + ht 3
  have hK : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (KX N uP uM) =
      Zi * Zi * J ℂ (∑ k, PowerSeries.derivative (R := PowerSeries ℂ) (ρP k) *
        PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := by
    have ht : ∀ k, HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
        FB.emb (N.D (uM * pPlus N k) * N.D (uP * pMinus N k)) =
        Zi * Zi * J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρP k) *
          PowerSeries.derivative (R := PowerSeries ℂ) (ρM k)) := by
      intro k
      rw [map_mul (J ℂ), map_mul FB.emb]
      linear_combination
        (HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (N.D (uP * pMinus N k))) * dP k +
        (Zi * J ℂ (PowerSeries.derivative (R := PowerSeries ℂ) (ρP k))) * dM k
    unfold KX
    rw [Fin.sum_univ_four, Fin.sum_univ_four, map_add, map_add, map_add, map_add (J ℂ),
      map_add (J ℂ), map_add (J ℂ)]
    linear_combination ht 0 + ht 1 + ht 2 + ht 3
  -- exact division by `z^{2n}`
  obtain ⟨hAr, hKr⟩ := hreg FB hord
  have hdiv : ∀ (x : LaurentSeries (LaurentSeries ℂ)) (W : PowerSeries (PowerSeries ℂ)),
      0 ≤ x.orderTop → x = Zi * Zi * J ℂ W → ∃ W' : PowerSeries (PowerSeries ℂ), x = J ℂ W' := by
    intro x W hx0 hxW
    have hJW : J ℂ W = Z2 * x := by
      rw [hxW]; linear_combination (-(J ℂ W)) * hZ2
    obtain ⟨W', hW'⟩ := J_dvd_of_le_orderTop W (2 * n) (by
      rw [hJW, HahnSeries.orderTop_mul, hZ2d, HahnSeries.orderTop_single one_ne_zero]
      exact le_add_of_nonneg_right hx0)
    refine ⟨W', ?_⟩
    rw [hxW, hW', map_mul, map_pow, ← hZ2J]
    linear_combination (J ℂ W') * hZ2
  obtain ⟨W, hA'⟩ := hdiv _ _ hAr hA
  obtain ⟨V, hK'⟩ := hdiv _ _ hKr hK
  -- Sundman: `0 ≤ m`
  have hm : 0 ≤ FB.m := by
    by_contra hneg
    rw [not_le] at hneg
    have hS := congrArg FB.emb (sundman N hu)
    simp only [map_add, map_sub, map_div₀, map_pow, map_ofNat, FB.emb_const] at hS
    have hJ : J ℂ (4 * V + W ^ 2) =
        HahnSeries.single (FB.m + FB.m) (1 : LaurentSeries ℂ) *
          (4 * (HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.U0 : ℂ)) -
            HahnSeries.C (algebraMap ℂ (LaurentSeries ℂ) (N.L0 : ℂ)) ^ 2)) := by
      have hzz : HahnSeries.single FB.m (1 : LaurentSeries ℂ) *
          HahnSeries.single FB.m (1 : LaurentSeries ℂ) =
          HahnSeries.single (FB.m + FB.m) (1 : LaurentSeries ℂ) := by
        rw [HahnSeries.single_mul_single, one_mul]
      rw [map_add, map_mul, map_pow, map_ofNat, ← hA', ← hK', ← hzz]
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
  obtain ⟨nn, hnn⟩ : ∃ nn : ℕ, (nn : ℤ) = FB.m := ⟨FB.m.toNat, Int.toNat_of_nonneg hm⟩
  have hzn : J ℂ ((PowerSeries.C PowerSeries.X) ^ nn) =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) := by
    rw [map_pow, J_C_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, hnn]
  have hW : HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (iOm N uP uM) =
      J ℂ (PowerSeries.C (PowerSeries.C (1 / 2 : ℂ)) * W +
        (PowerSeries.C PowerSeries.X) ^ nn *
          PowerSeries.C (PowerSeries.C (Complex.I * (N.L0 : ℂ)))) := by
    have h : iOm N uP uM = algebraMap ℂ N.L (1 / 2) * AX N uP uM +
          algebraMap ℂ N.L (Complex.I * (N.L0 : ℂ)) := by
      have h := ang_rel N hu
      unfold iC at h
      rw [map_mul, map_div₀, map_one, map_ofNat]
      linear_combination (1 / 2 : N.L) * h
    rw [h, map_add, map_mul, map_add, map_mul (J ℂ), map_mul (J ℂ), J_C_C, J_C_C, hzn, ← hA',
      FB.emb_const, FB.emb_const, algebraMap_laurent, algebraMap_laurent]
    ring
  obtain ⟨E, Ei, hE, hEr, hEir, hEd⟩ := exists_gauge ℂ
    (PowerSeries.C (PowerSeries.C (1 / 2 : ℂ)) * W +
      (PowerSeries.C PowerSeries.X) ^ nn *
        PowerSeries.C (PowerSeries.C (Complex.I * (N.L0 : ℂ))))
  have hEd' : serD FB.d E =
      HahnSeries.single FB.m (1 : LaurentSeries ℂ) * FB.emb (iOm N uP uM) * E := by
    rw [serD_eq_coefDeriv FB.toFlowCoeff hd, hEd, hW]
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5⟩ := exists_poleModel_of_gauge N FB hu hE hEd'
  exact ⟨FB, hFB, hord, hm, T, E, Ei, hT1, hT2, hT3, hE, hEr, hEir, hT4, hT5⟩

end DimTwoInertial
end Saari.EqualMass
