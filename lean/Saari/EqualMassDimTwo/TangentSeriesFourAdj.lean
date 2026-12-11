import Saari.EqualMassDimTwo.TangentSeriesFourAdjFrame
import Saari.EqualMassDimTwo.TangentSeriesFourAdjModel
import Saari.EqualMassDimTwo.TangentSeriesFourAdjCoeff

/-!
# Equal-Mass (`no_dim_two`, D2.6): four maximal poles with adjacent zeros, the exclusion
(TeX Section 4.8) (`0 sorry`)

* `adjCore_ratio_const`: in a divided series core with `U ≠ 0` the leading polar coefficients
  have constant ratios (contrapositive packaging of `AdjCore.false`);
* `fourAdj_const`: constant leading polar ratios at a place of the four-pole adjacent type;
* `infiniteFourAdjExclusion : InfiniteFourAdjExclusion`;
* `infiniteShapeLocalExclusions : InfiniteShapeLocalExclusions` (unconditional).
-/

namespace Saari.EqualMass
namespace DimTwoFourAdj

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs DimTwoInertial
  DimTwoDivisor DimTwoCount DimTwoClosure DimTwoPoleStar
open DimTwoTangent.Ord

local notation "FF" => LaurentSeries ℂ
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ (LaurentSeries ℂ)
local notation "ev" => PowerSeries.constantCoeff (R := LaurentSeries ℂ)
local notation "z" => (PowerSeries.X : PowerSeries (LaurentSeries ℂ))

/-- instance search does not find this through the nested Hahn-series structure. -/
local instance instIsRightCancelAddLaurent2FA :
    IsRightCancelAdd (LaurentSeries (LaurentSeries ℂ)) :=
  @AddRightCancelSemigroup.toIsRightCancelAdd _
    (inferInstance : AddRightCancelSemigroup (LaurentSeries (LaurentSeries ℂ)))

theorem adj_perm : ∀ f g : Fin 6, f ≠ g → f ≠ compEdge g →
    ∃ σ : Equiv.Perm (Fin 4), edgeMap σ 0 = f ∧ edgeMap σ 1 = g := by
  decide

theorem pol_cases : ∀ e : Fin 6, (e = 0 ∨ e = 1) ∨ (e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) := by
  decide

/-- Constant leading polar ratios in a divided series core with nonzero potential constant. -/
theorem adjCore_ratio_const {P : FlowCoeff ℂ FF} {s n j : ℕ} (K : AdjCore P s n j)
    (hU : K.U ≠ 0) : ∀ i i' : Fin 4, P.d (ev (K.xx i) / ev (K.xx i')) = 0 := by
  have hconst : ∀ i i' : Fin 4, P.d (adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i /
      adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i') = 0 := by
    by_contra h
    push Not at h
    obtain ⟨i, i', h⟩ := h
    exact K.false hU ⟨i, i', h⟩
  have hf : ∀ i : Fin 4, ev (K.xx i) ^ 2 * adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i = 1 := by
    obtain ⟨-, -, f0, f1, f2, f3, -, -⟩ := K.ev_facts
    intro i
    fin_cases i
    · exact f0
    · exact f1
    · exact f2
    · exact f3
  intro i i'
  have hi := hf i
  have hi' := hf i'
  have a0 : adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i ≠ 0 := by
    intro h; rw [h, mul_zero] at hi; exact zero_ne_one hi
  have b0 : adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i' ≠ 0 := by
    intro h; rw [h, mul_zero] at hi'; exact zero_ne_one hi'
  have y0 : ev (K.xx i') ≠ 0 := by
    intro h; rw [h] at hi'; simp at hi'
  obtain ⟨c, hc⟩ := P.const _ (hconst i i')
  obtain ⟨c', hc'⟩ := ratio_const_of_sq P (x := ev (K.xx i)) (y := ev (K.xx i'))
    (w := (adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i)⁻¹) (k := 1) (l := c)
    (by rw [map_one, one_mul]; exact eq_inv_of_mul_eq_one_left hi)
    (by rw [hc]; field_simp; linear_combination hi') y0
  rw [hc', mul_div_assoc, div_self y0, mul_one]
  exact FlowCoeff.d_algebraMap P c'

section Place

variable {N : DimTwoSurfaceModel} {P : DivisorialPlace ℂ N.L}

set_option maxHeartbeats 1600000 in
/-- **Constant leading polar ratios at a place of the four-pole adjacent type.** -/
theorem fourAdj_const (hfg : IntermediateField.adjoin ℂ (Set.range N.x) = ⊤)
    {τ : N.L} (hT : P.T = {τ}) (hX : IsTangential P.O N.D) (σ : Equiv.Perm (Fin 4))
    {n : ℕ} (hn : 0 < n) (hU0 : N.U0 ≠ 0) (FB₀ : TangentFlowBox ℂ FF N.D)
    (hord₀ : OrderClause P FB₀)
    {s0 s1 : ℤ} (hs0 : 0 < s0) (h0 : Ex (FB₀.emb (N.r (edgeMap σ 0))) (-s0))
    (hs1 : 0 < s1) (h1 : Ex (FB₀.emb (N.r (edgeMap σ 1))) (-s1))
    (hpol : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 →
      Ex (FB₀.emb (N.r (edgeMap σ e))) (n : ℤ)) :
    ∀ e f : Fin 6, (e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) → (f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5) → ∃ c : ℂ,
      Ge (FB₀.emb (N.r (edgeMap σ e) - algebraMap ℂ N.L c * N.r (edgeMap σ f))) ((n : ℤ) + 1) := by
  obtain ⟨FB, -, hord, T, s, hs, hT1, hTU, o0, o1, ty⟩ :=
    fourAdj_poleModel hfg hT hX σ hn FB₀ hord₀ hs0 h0 hs1 h1 hpol
  have tr : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 → Ex (T.rr (edgeMap σ e)) (n : ℤ) :=
    fun e he => by rw [hT1]; exact ex_transfer N P hord₀ hord (hpol e he)
  have hTU' : T.U ≠ 0 := by rw [hTU]; exact_mod_cast hU0
  have e2 : (2 : Fin 6) = 2 ∨ (2 : Fin 6) = 3 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5 := Or.inl rfl
  have e3 : (3 : Fin 6) = 2 ∨ (3 : Fin 6) = 3 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5 :=
    Or.inr (Or.inl rfl)
  have e4 : (4 : Fin 6) = 2 ∨ (4 : Fin 6) = 3 ∨ (4 : Fin 6) = 4 ∨ (4 : Fin 6) = 5 :=
    Or.inr (Or.inr (Or.inl rfl))
  have e5 : (5 : Fin 6) = 2 ∨ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4 ∨ (5 : Fin 6) = 5 :=
    Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨xx, hx3, hx2, hx4, hx5, hxx⟩ : ∃ xx : Fin 4 → PowerSeries FF,
      T.rr (edgeMap σ 3) = ofPS (z ^ n * xx 0) ∧ T.rr (edgeMap σ 2) = ofPS (z ^ n * xx 1) ∧
      T.rr (edgeMap σ 4) = ofPS (z ^ n * xx 2) ∧ T.rr (edgeMap σ 5) = ofPS (z ^ n * xx 3) ∧
      ∀ i j, FB.d (ev (xx i) / ev (xx j)) = 0 := by
    rcases ty with ty | ty
    · obtain ⟨j, K, hKU, k3, k2, k4, k5⟩ := (T.relabel σ).exists_adjCore hs hn o0 o1
        (tr 2 e2) (tr 3 e3) (tr 4 e4) (tr 5 e5) ty
      exact ⟨K.xx, k3, k2, k4, k5, adjCore_ratio_const K (by rw [hKU]; exact hTU')⟩
    · obtain ⟨j, K, hKU, k3, k2, k4, k5⟩ := (T.relabel σ).swap.exists_adjCore hs hn o0 o1
        (tr 2 e2) (tr 3 e3) (tr 4 e4) (tr 5 e5) ty
      exact ⟨K.xx, k3, k2, k4, k5, adjCore_ratio_const K (by rw [hKU]; exact hTU')⟩
  have hidx : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 →
      ∃ i : Fin 4, FB.emb (N.r (edgeMap σ e)) = ofPS (z ^ n * xx i) := by
    intro e he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨1, (hT1 _).symm.trans hx2⟩
    · exact ⟨0, (hT1 _).symm.trans hx3⟩
    · exact ⟨2, (hT1 _).symm.trans hx4⟩
    · exact ⟨3, (hT1 _).symm.trans hx5⟩
  intro e f he hf
  obtain ⟨i, hi⟩ := hidx e he
  obtain ⟨j, hj⟩ := hidx f hf
  have hne : ev (xx j) ≠ 0 := by
    intro h0
    have h1 : Ex (FB.emb (N.r (edgeMap σ f))) (n : ℤ) := ex_transfer N P hord₀ hord (hpol f hf)
    have h2 : Ge (FB.emb (N.r (edgeMap σ f))) ((n : ℤ) + 1) := by
      rw [hj, map_mul, ← single_nat]
      exact (Ex.single (n : ℤ)).ge.mul (Ge.ofPS_of_ev h0)
    have := h1.le_of_ge h2
    omega
  obtain ⟨c, hc⟩ := FB.toFlowCoeff.const _ (hxx i j)
  refine ⟨c, ge_transfer N P hord hord₀ ?_⟩
  have e1 : FB.emb (N.r (edgeMap σ e) - algebraMap ℂ N.L c * N.r (edgeMap σ f)) =
      HahnSeries.single (n : ℤ) (1 : FF) *
        ofPS (xx i - PowerSeries.C (algebraMap ℂ FF c) * xx j) := by
    rw [map_sub, map_mul, FB.emb_const, hi, hj, single_nat, ← map_mul,
      ← HahnSeries.ofPowerSeries_C, ← map_mul, ← map_sub]
    congr 1
    ring
  rw [e1]
  refine (Ex.single (n : ℤ)).ge.mul (Ge.ofPS_of_ev ?_)
  rw [map_sub, map_mul, PowerSeries.constantCoeff_C, hc, div_mul_cancel₀ _ hne, sub_self]

end Place

set_option maxHeartbeats 1600000 in
/-- **The universal `hFourAdj`** (TeX Section 4.8) for the real surface model. -/
theorem infiniteFourAdjExclusion : InfiniteFourAdjExclusion := by
  intro M P FB Nn ctx f' g' hfg' hfc' hf0 hg0 hrest
  obtain ⟨hX, -, -, -, -, hord, hN, hmin, e₁, f₁, hcf, hcd⟩ := ctx
  obtain ⟨τ, hT⟩ := M.divisorialPlace_T_singleton P
  have hr0 : ∀ e, M.core.r e ≠ 0 := r_ne_zero M.core
  have hR0 : ∀ e, FB.emb (M.core.r e)⁻¹ ≠ 0 := fun e =>
    (map_ne_zero FB.emb).mpr (inv_ne_zero (hr0 e))
  have hRo : ∀ e, Ex (FB.emb (M.core.r e)⁻¹) (FB.emb (M.core.r e)⁻¹).order := fun e =>
    (HahnSeries.order_eq_orderTop_of_ne_zero (hR0 e)).symm
  have hρo : ∀ e, Ex (FB.emb (M.core.r e)) (-(FB.emb (M.core.r e)⁻¹).order) := fun e => by
    have h := (hRo e).inv
    rwa [← map_inv₀, inv_inv] at h
  have hRge : ∀ e, Ge (FB.emb (M.core.r e)⁻¹) Nn := fun e => (hRo e).ge.mono (hmin e)
  obtain ⟨n, hnN⟩ : ∃ n : ℕ, (n : ℤ) = -Nn := ⟨(-Nn).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hn : 0 < n := by omega
  -- reduction to constancy of the leading star ratios
  suffices K : ∀ e f : Fin 6, (FB.emb (M.core.r e)⁻¹).order = Nn →
      (FB.emb (M.core.r f)⁻¹).order = Nn → ∃ c : ℂ, (FB.emb (M.core.r e)⁻¹).coeff Nn =
        algebraMap ℂ FF c * (FB.emb (M.core.r f)⁻¹).coeff Nn by
    have hf1 : (FB.emb (M.core.r f₁)⁻¹).order = Nn := by
      have h1 : (FB.emb (M.core.r f₁)⁻¹).orderTop ≤ ((Nn : ℤ) : WithTop ℤ) :=
        HahnSeries.orderTop_le_of_coeff_ne_zero hcf
      have h2 : Ge (FB.emb (M.core.r f₁)⁻¹) (FB.emb (M.core.r f₁)⁻¹).order := (hRo f₁).ge
      have h3 : (FB.emb (M.core.r f₁)⁻¹).order ≤ Nn := by exact_mod_cast le_trans h2 h1
      exact le_antisymm h3 (hmin f₁)
    by_cases he1 : (FB.emb (M.core.r e₁)⁻¹).order = Nn
    · obtain ⟨c, hc⟩ := K e₁ f₁ he1 hf1
      apply hcd
      rw [hc, mul_div_assoc, div_self hcf, mul_one]
      exact FlowCoeff.d_algebraMap FB.toFlowCoeff c
    · apply hcd
      have h0 : (FB.emb (M.core.r e₁)⁻¹).coeff Nn = 0 :=
        ge_coeff_eq_zero (hRo e₁).ge (lt_of_le_of_ne (hmin e₁) (Ne.symm he1))
      rw [h0, zero_div, map_zero]
  obtain ⟨σ, hσ0, hσ1⟩ := adj_perm f' g' hfg' hfc'
  have hinj := (edgeMap_bijective σ).injective
  have hst : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 →
      (FB.emb (M.core.r (edgeMap σ e))⁻¹).order = Nn := fun e he =>
    hrest _
      (fun h => by
        have h' := hinj (h.trans hσ0.symm)
        rcases he with rfl | rfl | rfl | rfl <;> exact absurd h' (by decide))
      (fun h => by
        have h' := hinj (h.trans hσ1.symm)
        rcases he with rfl | rfl | rfl | rfl <;> exact absurd h' (by decide))
  have hsurj : ∀ e' : Fin 6, ∃ e, edgeMap σ e = e' := (edgeMap_bijective σ).surjective
  have hpol_of : ∀ e' : Fin 6, (FB.emb (M.core.r e')⁻¹).order = Nn →
      ∃ e, (e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5) ∧ edgeMap σ e = e' := by
    intro e' he'
    obtain ⟨e, rfl⟩ := hsurj e'
    rcases pol_cases e with (rfl | rfl) | h
    · rw [hσ0] at he'; omega
    · rw [hσ1] at he'; omega
    · exact ⟨e, h, rfl⟩
  have hρst : ∀ e : Fin 6, e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 →
      Ex (FB.emb (M.core.r (edgeMap σ e))) (n : ℤ) := fun e he =>
    (hρo _).cast (by rw [hst e he]; omega)
  have hU0 : M.core.U0 ≠ 0 := by
    intro h
    have := M.core.hU0_sq
    rw [h] at this
    norm_num at this
  have hconst := fourAdj_const M.core_fg hT hX σ hn hU0 FB hord hf0
    (by rw [hσ0]; exact hρo f') hg0 (by rw [hσ1]; exact hρo g') hρst
  intro e f he hf
  obtain ⟨e0, he0, rfl⟩ := hpol_of e he
  obtain ⟨f0, hf0', rfl⟩ := hpol_of f hf
  obtain ⟨c, hc⟩ := hconst f0 e0 hf0' he0
  refine ⟨c, ?_⟩
  have key : (M.core.r (edgeMap σ e0))⁻¹ - algebraMap ℂ M.core.L c * (M.core.r (edgeMap σ f0))⁻¹ =
      (M.core.r (edgeMap σ f0) - algebraMap ℂ M.core.L c * M.core.r (edgeMap σ e0)) *
        ((M.core.r (edgeMap σ e0))⁻¹ * (M.core.r (edgeMap σ f0))⁻¹) := by
    have h1 := hr0 (edgeMap σ e0)
    have h2 := hr0 (edgeMap σ f0)
    field_simp
  have hG : Ge (FB.emb ((M.core.r (edgeMap σ e0))⁻¹ -
      algebraMap ℂ M.core.L c * (M.core.r (edgeMap σ f0))⁻¹)) (Nn + 1) := by
    rw [key, map_mul, map_mul]
    exact (hc.mul ((hRge _).mul (hRge _))).mono (by omega)
  have h0 := ge_coeff_eq_zero hG (lt_add_one Nn)
  rw [map_sub, map_mul, FB.emb_const, HahnSeries.coeff_sub, HahnSeries.C_apply] at h0
  have h1 := HahnSeries.coeff_single_mul_add (r := algebraMap ℂ FF c)
    (x := FB.emb (M.core.r (edgeMap σ f0))⁻¹) (a := Nn) (b := 0)
  rw [add_zero] at h1
  rw [h1] at h0
  exact sub_eq_zero.mp h0

/-- **`HInf`, unconditional**: `InfiniteShapeLocalExclusions` (R3 of `Saari.EqualMassDimTwo.Closure`). -/
theorem infiniteShapeLocalExclusions : InfiniteShapeLocalExclusions :=
  infiniteShapeLocalExclusions_of_fourAdj infiniteFourAdjExclusion

end DimTwoFourAdj
end Saari.EqualMass
