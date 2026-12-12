import Saari.EqualMassDimTwo.TangentSeriesPoleStar
import Saari.EqualMassDimTwo.TangentSeriesFourAdjOrders

/-!
# Equal-Mass (`no_dim_two`): four maximal poles with adjacent zeros, the frame of a
maximal pole edge and the pole model (TeX Section 4.8, `sec:d2-tangent-four-adjacent`) (`0 sorry`)

* `rot_newton`: Newton's equations of a reoriented frame in a tangential flow box;
* `fourAdj_poleModel`: at a tangential place with zeros at the edges `σ{0,1}`, `σ{0,2}` and poles of
  order `n` at the other four edges, the frame of the polar edge `σ{1,2}` has holomorphic rescaled
  coordinates, a regular rotation rate (Newton-equation argument), hence a `TangentPoleModel` with
  the orders of `FourAdjType`.
-/

namespace Saari.EqualMass
namespace DimTwoFourAdj

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs DimTwoInertial
  DimTwoDivisor DimTwoCount DimTwoClosure DimTwoPoleStar
open DimTwoTangent.Ord

local notation "FF" => LaurentSeries ℂ

/-- instance search does not find this through the nested Hahn-series structure. -/
local instance instIsRightCancelAddLaurent2'' :
    IsRightCancelAdd (LaurentSeries (LaurentSeries ℂ)) :=
  @AddRightCancelSemigroup.toIsRightCancelAdd _
    (inferInstance : AddRightCancelSemigroup (LaurentSeries (LaurentSeries ℂ)))

theorem ex_unit {F : Type*} [Field F] {E Ei : LaurentSeries F} (h : E * Ei = 1) (hE : Ge E 0)
    (hEi : Ge Ei 0) : Ex E 0 ∧ Ex Ei 0 :=
  ex_of_mul_ge hE hEi (by rw [h]; exact Ex.one.cast (by norm_num))

section Model

variable {F : Type*} [Field F] [Algebra ℂ F] (N : DimTwoSurfaceModel) (FB : TangentFlowBox ℂ F N.D)

/-- **Newton's equations of a reoriented frame** with scaled rotation rate
`w = z^m emb (i ω_r)`. -/
theorem rot_newton {uP uM : N.L} (hu : uP * uM = 1) (k : Fin 4) :
    (serD FB.d (serD FB.d (FB.emb (uM * pPlus N k))) +
        2 * (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) *
          serD FB.d (FB.emb (uM * pPlus N k)) +
        (serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) +
          (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) ^ 2) *
            FB.emb (uM * pPlus N k) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase k,
        FB.emb (N.r (edgeOfPair k j)) ^ 3 *
          (FB.emb (uM * pPlus N j) - FB.emb (uM * pPlus N k))) ∧
    (serD FB.d (serD FB.d (FB.emb (uP * pMinus N k))) -
        2 * (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) *
          serD FB.d (FB.emb (uP * pMinus N k)) +
        (-serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) +
          (HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM)) ^ 2) *
            FB.emb (uP * pMinus N k) =
      HahnSeries.single (2 * FB.m) (1 : F) * ∑ j ∈ univ.erase k,
        FB.emb (N.r (edgeOfPair k j)) ^ 3 *
          (FB.emb (uP * pMinus N j) - FB.emb (uP * pMinus N k))) := by
  have hz : HahnSeries.single FB.m (1 : F) * HahnSeries.single (-FB.m) (1 : F) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  have hzz : HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) =
      HahnSeries.single (2 * FB.m) (1 : F) := by
    rw [HahnSeries.single_mul_single, one_mul, two_mul]
  have hXz : ∀ f : N.L, serD FB.d (FB.emb f) =
      HahnSeries.single FB.m (1 : F) * FB.emb (N.D f) := by
    intro f
    rw [FB.emb_X_eq]
    linear_combination (-serD FB.d (FB.emb f)) * hz
  have hleib : ∀ a b : LaurentSeries F,
      serD FB.d (a * b) = a * serD FB.d b + b * serD FB.d a := by
    intro a b
    rw [Derivation.leibniz]; rfl
  obtain ⟨w, hw⟩ : ∃ w : LaurentSeries F,
      w = HahnSeries.single FB.m (1 : F) * FB.emb (iOm N uP uM) := ⟨_, rfl⟩
  rw [← hw]
  constructor
  · have hvP : HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus N k) =
        serD FB.d (FB.emb (uM * pPlus N k)) + w * FB.emb (uM * pPlus N k) := by
      have h := congrArg FB.emb (rvelP N hu k)
      rw [map_add, map_mul (f := FB.emb) (iOm N uP uM)] at h
      rw [hXz, hw]
      linear_combination HahnSeries.single FB.m (1 : F) * h
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus N k)) +
        w * (HahnSeries.single FB.m (1 : F) * FB.emb (uM * vPlus N k)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uM * ∑ j ∈ univ.erase k,
            N.r (edgeOfPair k j) ^ 3 * (pPlus N j - pPlus N k)) := by
      have h := congrArg FB.emb (raccP N hu k)
      rw [map_add, map_mul (f := FB.emb) (iOm N uP uM)] at h
      rw [serD_single_mul, hXz, hw]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have key : serD FB.d (serD FB.d (FB.emb (uM * pPlus N k))) +
        2 * w * serD FB.d (FB.emb (uM * pPlus N k)) + (serD FB.d w + w ^ 2) *
          FB.emb (uM * pPlus N k) =
        serD FB.d (serD FB.d (FB.emb (uM * pPlus N k)) + w * FB.emb (uM * pPlus N k)) +
          w * (serD FB.d (FB.emb (uM * pPlus N k)) + w * FB.emb (uM * pPlus N k)) := by
      rw [map_add, hleib]; ring
    rw [key, ← hvP, ha, hzz, emb_force]
    simp only [map_pow]
  · have hvM : HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus N k) =
        serD FB.d (FB.emb (uP * pMinus N k)) + -w * FB.emb (uP * pMinus N k) := by
      have h := congrArg FB.emb (rvelM N hu k)
      rw [map_sub, map_mul (f := FB.emb) (iOm N uP uM)] at h
      rw [hXz, hw]
      linear_combination HahnSeries.single FB.m (1 : F) * h
    have ha : serD FB.d (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus N k)) +
        -w * (HahnSeries.single FB.m (1 : F) * FB.emb (uP * vMinus N k)) =
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) *
          FB.emb (uP * ∑ j ∈ univ.erase k,
            N.r (edgeOfPair k j) ^ 3 * (pMinus N j - pMinus N k)) := by
      have h := congrArg FB.emb (raccM N hu k)
      rw [map_sub, map_mul (f := FB.emb) (iOm N uP uM)] at h
      rw [serD_single_mul, hXz, hw]
      linear_combination
        HahnSeries.single FB.m (1 : F) * HahnSeries.single FB.m (1 : F) * h
    have key : serD FB.d (serD FB.d (FB.emb (uP * pMinus N k))) -
        2 * w * serD FB.d (FB.emb (uP * pMinus N k)) + (-serD FB.d w + w ^ 2) *
          FB.emb (uP * pMinus N k) =
        serD FB.d (serD FB.d (FB.emb (uP * pMinus N k)) + -w * FB.emb (uP * pMinus N k)) +
          -w * (serD FB.d (FB.emb (uP * pMinus N k)) + -w * FB.emb (uP * pMinus N k)) := by
      rw [map_add, hleib, map_neg]; ring
    rw [key, ← hvM, ha, hzz, emb_force]
    simp only [map_pow]

/-- The algebraic relations of the columns of a reoriented frame, relabelled. -/
theorem cols (σ : Equiv.Perm (Fin 4)) {uP uM : N.L} (hu : uP * uM = 1) :
    (∑ i, FB.emb (uM * pPlus N (σ i)) = 0) ∧ (∑ i, FB.emb (uP * pMinus N (σ i)) = 0) ∧
    (∑ i, FB.emb (uM * pPlus N (σ i)) * FB.emb (uP * pMinus N (σ i)) = 1) ∧
    (∀ e : Fin 6, FB.emb (N.r (edgeMap σ e)) ^ 2 *
      ((FB.emb (uM * pPlus N (σ (sqDistPair e).2)) - FB.emb (uM * pPlus N (σ (sqDistPair e).1))) *
        (FB.emb (uP * pMinus N (σ (sqDistPair e).2)) -
          FB.emb (uP * pMinus N (σ (sqDistPair e).1)))) = 1) ∧
    Ge (∑ e, FB.emb (N.r (edgeMap σ e))) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_sum, ← Finset.mul_sum, Equiv.sum_comp σ (pPlus N), sum_pPlus, mul_zero, map_zero]
  · rw [← map_sum, ← Finset.mul_sum, Equiv.sum_comp σ (pMinus N), sum_pMinus, mul_zero, map_zero]
  · have h1 : ∀ i, FB.emb (uM * pPlus N (σ i)) * FB.emb (uP * pMinus N (σ i)) =
        FB.emb ((fun j => pPlus N j * pMinus N j) (σ i)) := fun i => by
      rw [← map_mul]
      congr 1
      simp only []
      linear_combination (pPlus N (σ i) * pMinus N (σ i)) * hu
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum,
      Equiv.sum_comp σ (fun j => pPlus N j * pMinus N j), sum_pPlus_mul_pMinus, map_one]
  · have hZ0 : ∀ e : Fin 6, FB.emb (N.r e) ^ 2 *
        ((FB.emb (uM * pPlus N (sqDistPair e).2) - FB.emb (uM * pPlus N (sqDistPair e).1)) *
          (FB.emb (uP * pMinus N (sqDistPair e).2) -
            FB.emb (uP * pMinus N (sqDistPair e).1))) = 1 := by
      intro e
      have h2 : (uM * pPlus N (sqDistPair e).2 - uM * pPlus N (sqDistPair e).1) *
          (uP * pMinus N (sqDistPair e).2 - uP * pMinus N (sqDistPair e).1) = N.Z e := by
        rw [Z_eq]
        linear_combination ((pPlus N (sqDistPair e).2 - pPlus N (sqDistPair e).1) *
          (pMinus N (sqDistPair e).2 - pMinus N (sqDistPair e).1)) * hu
      rw [← map_sub, ← map_sub, ← map_mul, h2, ← map_pow, ← map_mul, mul_comm,
        N.hZr_inv, map_one]
    exact relabel_sq σ (fun e => FB.emb (N.r e)) (fun i => FB.emb (uM * pPlus N i))
      (fun i => FB.emb (uP * pMinus N i)) hZ0
  · have e1 := relabel_sum σ (fun e => FB.emb (N.r e))
    beta_reduce at e1
    rw [e1, ← map_sum, N.hr_sum, FB.emb_const, ← HahnSeries.ofPowerSeries_C]
    exact Ge.ofPS _

end Model

section Place

variable {N : DimTwoSurfaceModel} {P : DivisorialPlace ℂ N.L}

set_option maxHeartbeats 3200000 in
/-- **Pole model in the frame of a maximal pole edge** (TeX Section `sec:d2-tangent-four-adjacent`). -/
theorem fourAdj_poleModel (hfg : IntermediateField.adjoin ℂ (Set.range N.x) = ⊤)
    {τ : N.L} (hT : P.T = {τ}) (hX : IsTangential P.O N.D) (σ : Equiv.Perm (Fin 4))
    {n : ℕ} (hn : 0 < n) (FB₀ : TangentFlowBox ℂ FF N.D) (hord₀ : OrderClause P FB₀)
    {s0 s1 : ℤ} (hs0 : 0 < s0) (h0 : Ex (FB₀.emb (N.r (edgeMap σ 0))) (-s0))
    (hs1 : 0 < s1) (h1 : Ex (FB₀.emb (N.r (edgeMap σ 1))) (-s1))
    (hpol : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 →
      Ex (FB₀.emb (N.r (edgeMap σ e))) (n : ℤ)) :
    ∃ FB : TangentFlowBox ℂ FF N.D, FB.toFlowCoeff = laurentFlowCoeff ℂ ∧ OrderClause P FB ∧
      ∃ (T : TangentPoleModel FB.toFlowCoeff FB.m) (s : ℕ), 0 < s ∧
        (∀ e, T.rr e = FB.emb (N.r e)) ∧ T.U = (N.U0 : ℂ) ∧
        Ex (T.rr (edgeMap σ 0)) (-(s : ℤ)) ∧ Ex (T.rr (edgeMap σ 1)) (-(s : ℤ)) ∧
        (FourAdjType (fun i => T.p (σ i)) (fun i => T.q (σ i)) s n ∨
          FourAdjType (fun i => T.q (σ i)) (fun i => T.p (σ i)) s n) := by
  classical
  have hr0 : ∀ e, N.r e ≠ 0 := r_ne_zero N
  -- the frame of the polar edge `σ{1,2}`
  obtain ⟨c1, c2, c3, c4, c5⟩ := cols N FB₀ σ (uP := 1) (uM := 1) (one_mul 1)
  have h3z := c4 3
  have hsq : sqDistPair 3 = (1, 2) := rfl
  simp only [hsq, one_mul] at h3z
  have hΔ : pPlus N (σ 2) - pPlus N (σ 1) ≠ 0 := by
    intro h
    rw [← map_sub, h, FB₀.emb.map_zero, zero_mul, mul_zero] at h3z
    exact zero_ne_one h3z
  have hL3 : N.r (edgeMap σ 3) ^ 2 * ((pPlus N (σ 2) - pPlus N (σ 1)) *
      (pMinus N (σ 2) - pMinus N (σ 1))) = 1 := by
    apply FB₀.emb.injective
    rw [map_mul, map_pow, map_mul, map_sub, map_sub, FB₀.emb.map_one]
    exact h3z
  obtain ⟨uP, huP⟩ : ∃ uP : N.L, uP = N.r (edgeMap σ 3) * (pPlus N (σ 2) - pPlus N (σ 1)) :=
    ⟨_, rfl⟩
  obtain ⟨uM, huM⟩ : ∃ uM : N.L, uM = (N.r (edgeMap σ 3) * (pPlus N (σ 2) - pPlus N (σ 1)))⁻¹ :=
    ⟨_, rfl⟩
  have hu : uP * uM = 1 := by
    rw [huP, huM]; exact mul_inv_cancel₀ (mul_ne_zero (hr0 _) hΔ)
  have eA : uM * pPlus N (σ 2) - uM * pPlus N (σ 1) = (N.r (edgeMap σ 3))⁻¹ := by
    have := hr0 (edgeMap σ 3)
    rw [huM]
    field_simp
  have eB : uP * pMinus N (σ 2) - uP * pMinus N (σ 1) = (N.r (edgeMap σ 3))⁻¹ := by
    have := hr0 (edgeMap σ 3)
    rw [huP]
    apply eq_inv_of_mul_eq_one_left
    linear_combination hL3
  have e2 : (2 : Fin 6) = 2 ∨ (2 : Fin 6) = 3 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5 := Or.inl rfl
  have e3 : (3 : Fin 6) = 2 ∨ (3 : Fin 6) = 3 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5 :=
    Or.inr (Or.inl rfl)
  have e4 : (4 : Fin 6) = 2 ∨ (4 : Fin 6) = 3 ∨ (4 : Fin 6) = 4 ∨ (4 : Fin 6) = 5 :=
    Or.inr (Or.inr (Or.inl rfl))
  have e5 : (5 : Fin 6) = 2 ∨ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4 ∨ (5 : Fin 6) = 5 :=
    Or.inr (Or.inr (Or.inr rfl))
  -- the orders of the frame in every flow box computing the valuation
  have main : ∀ FB : TangentFlowBox ℂ FF N.D, OrderClause P FB → ∃ s : ℕ, 0 < s ∧
      Ex (FB.emb (N.r (edgeMap σ 0))) (-(s : ℤ)) ∧ Ex (FB.emb (N.r (edgeMap σ 1))) (-(s : ℤ)) ∧
      (FourAdjType (fun i => FB.emb (uM * pPlus N (σ i)))
          (fun i => FB.emb (uP * pMinus N (σ i))) s n ∨
        FourAdjType (fun i => FB.emb (uP * pMinus N (σ i)))
          (fun i => FB.emb (uM * pPlus N (σ i))) s n) := by
    intro FB hord
    obtain ⟨d1, d2, d3, d4, d5⟩ := cols N FB σ hu
    have x3 := ex_transfer N P hord₀ hord (hpol 3 e3)
    refine fourAdj_frame (A := fun i => FB.emb (uM * pPlus N (σ i)))
      (B := fun i => FB.emb (uP * pMinus N (σ i))) (ρ := fun e => FB.emb (N.r (edgeMap σ e)))
      hn d1 d2 d3 d4 d5 (ex_transfer N P hord₀ hord h0) hs0 (ex_transfer N P hord₀ hord h1) hs1
      (ex_transfer N P hord₀ hord (hpol 2 e2)) x3
      (ex_transfer N P hord₀ hord (hpol 4 e4)) (ex_transfer N P hord₀ hord (hpol 5 e5)) ?_ ?_
    · change Ex (FB.emb (uM * pPlus N (σ 2)) - FB.emb (uM * pPlus N (σ 1))) _
      rw [← map_sub, eA, map_inv₀]
      exact x3.inv
    · change Ex (FB.emb (uP * pMinus N (σ 2)) - FB.emb (uP * pMinus N (σ 1))) _
      rw [← map_sub, eB, map_inv₀]
      exact x3.inv
  -- every entry of both columns has a pole of order at most `n`
  have hall : ∀ k, Ge (FB₀.emb (uM * pPlus N k)) (-(n : ℤ)) ∧
      Ge (FB₀.emb (uP * pMinus N k)) (-(n : ℤ)) := by
    intro k
    obtain ⟨j, rfl⟩ := σ.surjective k
    obtain ⟨s, -, -, -, ty | ty⟩ := main FB₀ hord₀
    · exact ⟨ty.2.2.2.2.1 j, ty.2.2.2.2.2.1 j⟩
    · exact ⟨ty.2.2.2.2.2.1 j, ty.2.2.2.2.1 j⟩
  have hmem : ∀ ϖ : P.O, Irreducible ϖ → ∀ v : N.L, Ge (FB₀.emb v) (-(n : ℤ)) →
      ∃ y : P.O, algebraMap P.O N.L y = algebraMap P.O N.L ϖ ^ n * v := by
    intro ϖ hϖ v hv
    apply mem_of_orderTop_nonneg_of_hord FB₀.emb hord₀
    obtain ⟨k, hk, hk'⟩ := hord₀ ϖ hϖ.ne_zero
    have hk1 : k = 1 := by
      rw [IsDiscreteValuationRing.addVal_uniformizer hϖ] at hk
      exact_mod_cast hk.symm
    subst hk1
    have h1' : Ex (FB₀.emb (algebraMap P.O N.L ϖ)) 1 := hk'
    rw [map_mul, map_pow]
    exact ((h1'.pow n).ge.mul hv).mono (by omega)
  have hreg : ∀ FB : TangentFlowBox ℂ FF N.D,
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) →
      0 ≤ (HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)).orderTop ∧
      0 ≤ (HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
        FB.emb (KX N uP uM)).orderTop := by
    intro FB hord
    obtain ⟨s, hs, o0, o1, ty⟩ := main FB hord
    obtain ⟨w, hw⟩ : ∃ w : LaurentSeries FF,
        w = HahnSeries.single FB.m (1 : FF) * FB.emb (iOm N uP uM) := ⟨_, rfl⟩
    have NA : ∀ i, serD FB.d (serD FB.d (FB.emb (uM * pPlus N (σ i)))) +
        2 * w * serD FB.d (FB.emb (uM * pPlus N (σ i))) +
        (serD FB.d w + w ^ 2) * FB.emb (uM * pPlus N (σ i)) =
        HahnSeries.single (2 * FB.m) (1 : FF) * ∑ j ∈ univ.erase i,
          (fun e => FB.emb (N.r (edgeMap σ e))) (edgeOfPair i j) ^ 3 *
            ((fun i => FB.emb (uM * pPlus N (σ i))) j -
              (fun i => FB.emb (uM * pPlus N (σ i))) i) := by
      intro i
      rw [hw]
      exact ((rot_newton N FB hu (σ i)).1).trans
        (congrArg (HahnSeries.single (2 * FB.m) (1 : FF) * ·)
          (relabel_force σ (fun e => FB.emb (N.r e)) (fun k => FB.emb (uM * pPlus N k)) i).symm)
    have NB : ∀ i, serD FB.d (serD FB.d (FB.emb (uP * pMinus N (σ i)))) -
        2 * w * serD FB.d (FB.emb (uP * pMinus N (σ i))) +
        (-serD FB.d w + w ^ 2) * FB.emb (uP * pMinus N (σ i)) =
        HahnSeries.single (2 * FB.m) (1 : FF) * ∑ j ∈ univ.erase i,
          (fun e => FB.emb (N.r (edgeMap σ e))) (edgeOfPair i j) ^ 3 *
            ((fun i => FB.emb (uP * pMinus N (σ i))) j -
              (fun i => FB.emb (uP * pMinus N (σ i))) i) := by
      intro i
      rw [hw]
      exact ((rot_newton N FB hu (σ i)).2).trans
        (congrArg (HahnSeries.single (2 * FB.m) (1 : FF) * ·)
          (relabel_force σ (fun e => FB.emb (N.r e)) (fun k => FB.emb (uP * pMinus N k)) i).symm)
    have p2 := ex_transfer N P hord₀ hord (hpol 2 e2)
    have p3 := ex_transfer N P hord₀ hord (hpol 3 e3)
    have p4 := ex_transfer N P hord₀ hord (hpol 4 e4)
    have p5 := ex_transfer N P hord₀ hord (hpol 5 e5)
    have hwm : Ge w 0 ∧ 3 * (s : ℤ) ≤ 2 * FB.m := by
      rcases ty with ty | ty
      · exact rot_regular FB.d (ρ := fun e => FB.emb (N.r (edgeMap σ e))) hs hn o0 o1 p2 p3 p4 p5
          ty NA NB
      · have h := rot_regular FB.d (ρ := fun e => FB.emb (N.r (edgeMap σ e))) (w := -w) hs hn
          o0 o1 p2 p3 p4 p5 ty
          (fun i => by rw [map_neg]; linear_combination NB i)
          (fun i => by rw [map_neg]; linear_combination NA i)
        exact ⟨by have := h.1.neg; rwa [neg_neg] at this, h.2⟩
    obtain ⟨gw, hm3⟩ := hwm
    have hm : 0 ≤ FB.m := by omega
    have gconst : ∀ c : ℂ, Ge (FB.emb (algebraMap ℂ N.L c)) 0 := fun c => by
      rw [FB.emb_const, ← HahnSeries.ofPowerSeries_C]
      exact Ge.ofPS _
    have E2 := Ex.ofNat (F := FF) 2
    have gz : Ge (HahnSeries.single FB.m (1 : FF) : LaurentSeries FF) 0 :=
      (Ex.single FB.m).ge.mono hm
    have hAXe : HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM) =
        2 * w - HahnSeries.single FB.m (1 : FF) *
          FB.emb (algebraMap ℂ N.L (2 * Complex.I * (N.L0 : ℂ))) := by
      have h := congrArg FB.emb (ang_rel N hu)
      have hc : (2 : N.L) * iC N * algebraMap ℂ N.L (N.L0 : ℂ) =
          algebraMap ℂ N.L (2 * Complex.I * (N.L0 : ℂ)) := by
        unfold iC
        rw [map_mul, map_mul, map_ofNat]
      rw [hc, map_add, map_mul, map_ofNat] at h
      rw [hw]
      linear_combination (-HahnSeries.single FB.m (1 : FF)) * h
    have gAX : Ge (HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)) 0 := by
      rw [hAXe]
      have t1 : Ge (2 * w) 0 := (E2.ge.mul gw).mono (by norm_num)
      have t2 : Ge (HahnSeries.single FB.m (1 : FF) *
          FB.emb (algebraMap ℂ N.L (2 * Complex.I * (N.L0 : ℂ)))) 0 :=
        (gz.mul (gconst _)).mono (by norm_num)
      exact t1.sub t2
    refine ⟨gAX, ?_⟩
    have hS := congrArg FB.emb (sundman N hu)
    simp only [map_add, map_sub, map_div₀, map_pow, map_ofNat] at hS
    have hKe : HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
        FB.emb (KX N uP uM) =
        HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
          (FB.emb (algebraMap ℂ N.L (N.U0 : ℂ)) - FB.emb (algebraMap ℂ N.L (N.L0 : ℂ)) ^ 2) -
        (HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)) ^ 2 * (4 : LaurentSeries FF)⁻¹ := by
      linear_combination
        (HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF)) * hS
    have i4 : Ge ((4 : LaurentSeries FF))⁻¹ 0 := (Ex.ofNat (F := FF) 4).inv.ge.mono (by omega)
    change Ge _ 0
    rw [hKe]
    have t3 : Ge (FB.emb (algebraMap ℂ N.L (N.L0 : ℂ)) ^ 2) 0 :=
      ((gconst _).pow 2).mono (by norm_num)
    have t4 : Ge ((HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)) ^ 2) 0 :=
      (gAX.pow 2).mono (by norm_num)
    have t5 : Ge (HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
        (FB.emb (algebraMap ℂ N.L (N.U0 : ℂ)) - FB.emb (algebraMap ℂ N.L (N.L0 : ℂ)) ^ 2)) 0 :=
      ((gz.mul gz).mul ((gconst _).sub t3)).mono (by norm_num)
    have t6 : Ge ((HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)) ^ 2 *
        (4 : LaurentSeries FF)⁻¹) 0 := (t4.mul i4).mono (by norm_num)
    exact t5.sub t6
  obtain ⟨FB, hFB, hord, -, T, E, Ei, hT1, hTU, -, hEE, hE0, hEi0, hTp, hTq⟩ :=
    exists_poleModel_of_frame N hfg P hT hX hu n
      (fun ϖ hϖ k => hmem ϖ hϖ _ (hall k).1) (fun ϖ hϖ k => hmem ϖ hϖ _ (hall k).2) hreg
  obtain ⟨uE, uEi⟩ := ex_unit hEE hE0 hEi0
  have x3 := ex_transfer N P hord₀ hord (hpol 3 e3)
  have tr : ∀ {e : Fin 6} {k : ℤ}, Ex (FB₀.emb (N.r (edgeMap σ e))) k →
      Ex (T.rr (edgeMap σ e)) k := fun {e k} h => by
    rw [hT1]; exact ex_transfer N P hord₀ hord h
  have hUσ : Ge (∑ e, T.rr (edgeMap σ e)) 0 := by
    have h := (T.relabel σ).hU
    change ∑ e, T.rr (edgeMap σ e) = _ at h
    rw [h, ← HahnSeries.ofPowerSeries_C]
    exact Ge.ofPS _
  obtain ⟨s, hs, o0, o1, ty⟩ := fourAdj_frame (A := fun i => T.p (σ i))
    (B := fun i => T.q (σ i)) (ρ := fun e => T.rr (edgeMap σ e)) hn
    (T.relabel σ).hp_sum (T.relabel σ).hq_sum (T.relabel σ).hinertia (T.relabel σ).hZr hUσ
    (tr h0) hs0 (tr h1) hs1 (tr (hpol 2 e2)) (tr (hpol 3 e3)) (tr (hpol 4 e4)) (tr (hpol 5 e5))
    (by
      change Ex (T.p (σ 2) - T.p (σ 1)) _
      rw [hTp, hTp, ← mul_sub, ← map_sub, eA, map_inv₀]
      exact (uE.mul x3.inv).cast (by omega))
    (by
      change Ex (T.q (σ 2) - T.q (σ 1)) _
      rw [hTq, hTq, ← mul_sub, ← map_sub, eB, map_inv₀]
      exact (uEi.mul x3.inv).cast (by omega))
  exact ⟨FB, hFB, hord, T, s, hs, hT1, hTU, o0, o1, ty⟩

end Place

end DimTwoFourAdj
end Saari.EqualMass
