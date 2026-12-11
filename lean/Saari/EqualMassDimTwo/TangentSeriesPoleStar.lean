import Saari.EqualMassDimTwo.Closure
import Saari.EqualMassDimTwo.TangentCriticalStar
import Saari.EqualMassDimTwo.TangentSeriesPoleGauge
import Saari.EqualMassDimTwo.TangentSeriesPoleOrders

/-!
# Equal-Mass (`no_dim_two`, D2.6): the star of three maximal poles at a real place
(`0 sorry`)

TeX Sections 4.9-4.10 for the real surface model: `infiniteStarExclusion : InfiniteStarExclusion`
(the universal `hStar'` of `Saari.EqualMassDimTwo.Closure`), with no remaining hypothesis.

* `RegPol`: a reoriented frame with one regular and one polar column (frame of the star centre);
* `star_const_of_regPol`: such a frame gives constant ratios of the leading star coefficients
  (pole model of `exists_poleModel_of_frame`, `star_ratio_const_of_orders`,
  `criticalStarExclusion`); the statement does not depend on the flow box;
* `infiniteStarExclusion`.
-/

namespace Saari.EqualMass
namespace DimTwoPoleStar

open Finset DimTwoTrdeg DimTwoTangent DimTwoFlowBox DimTwoGraphs DimTwoInertial
  DimTwoDivisor DimTwoCount DimTwoClosure
open DimTwoTangent.Ord

local notation "FF" => LaurentSeries ℂ
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ (LaurentSeries ℂ)
local notation "ev" => PowerSeries.constantCoeff (R := LaurentSeries ℂ)
local notation "z" => (PowerSeries.X : PowerSeries (LaurentSeries ℂ))

/-- A frame with a regular column `c` (`c 3 = 1`, triangle differences of order `≥ 2s + 2n`) and a
polar column `dd` (poles of order `≤ 2n`, regular at the star centre `3`). -/
def RegPol {L : Type*} [Field L] (φ : L →+* LaurentSeries FF) (c dd : Fin 4 → L) (s n : ℕ) :
    Prop :=
  c 3 = 1 ∧ Ge (φ (c 0)) 0 ∧ Ge (φ (c 0 - c 1)) ((2 * s + 2 * n : ℕ) : ℤ) ∧
    Ge (φ (c 0 - c 2)) ((2 * s + 2 * n : ℕ) : ℤ) ∧
    Ge (φ (dd 0)) (-((2 * n : ℕ) : ℤ)) ∧ Ge (φ (dd 1)) (-((2 * n : ℕ) : ℤ)) ∧
    Ge (φ (dd 2)) (-((2 * n : ℕ) : ℤ)) ∧ Ge (φ (dd 3)) 0

theorem RegPol.all {L : Type*} [Field L] {φ : L →+* LaurentSeries FF} {c dd : Fin 4 → L}
    {s n : ℕ} (h : RegPol φ c dd s n) (j : Fin 4) :
    Ge (φ (c j)) 0 ∧ Ge (φ (dd j)) (-((2 * n : ℕ) : ℤ)) := by
  obtain ⟨h3, h0, h01, h02, d0, d1, d2, d3⟩ := h
  have c1 : Ge (φ (c 1)) 0 := by
    have e : φ (c 1) = φ (c 0) - φ (c 0 - c 1) := by rw [map_sub]; ring
    rw [e]; exact h0.sub (h01.mono (by omega))
  have c2 : Ge (φ (c 2)) 0 := by
    have e : φ (c 2) = φ (c 0) - φ (c 0 - c 2) := by rw [map_sub]; ring
    rw [e]; exact h0.sub (h02.mono (by omega))
  have c3 : Ge (φ (c 3)) 0 := by rw [h3, map_one]; exact Ex.one.ge
  fin_cases j
  · exact ⟨h0, d0⟩
  · exact ⟨c1, d1⟩
  · exact ⟨c2, d2⟩
  · exact ⟨c3, d3.mono (by omega)⟩

theorem ex_pow {F : Type*} [Field F] {x : LaurentSeries F} {k : ℤ} (h : Ex x k) (j : ℕ) :
    Ex (x ^ j) (j * k) := by
  induction j with
  | zero => simpa using (Ex.one (F := F))
  | succ j ih =>
    rw [pow_succ]
    exact (ih.mul h).cast (by push_cast; ring)

/-- instance search does not find this through the nested Hahn-series structure. -/
local instance instIsRightCancelAddLaurent2' :
    IsRightCancelAdd (LaurentSeries (LaurentSeries ℂ)) :=
  @AddRightCancelSemigroup.toIsRightCancelAdd _
    (inferInstance : AddRightCancelSemigroup (LaurentSeries (LaurentSeries ℂ)))

section Place

variable (N : DimTwoSurfaceModel) (P : DivisorialPlace ℂ N.L)

theorem ge_transfer {FB₁ FB₂ : TangentFlowBox ℂ FF N.D} (h₁ : OrderClause P FB₁)
    (h₂ : OrderClause P FB₂) {f : N.L} {k : ℤ} (h : Ge (FB₁.emb f) k) : Ge (FB₂.emb f) k := by
  unfold Ge at h ⊢
  rw [orderTop_eq_of_hord (O := P.O) FB₂.emb FB₁.emb h₂ h₁ f]
  exact h

theorem ex_transfer {FB₁ FB₂ : TangentFlowBox ℂ FF N.D} (h₁ : OrderClause P FB₁)
    (h₂ : OrderClause P FB₂) {f : N.L} {k : ℤ} (h : Ex (FB₁.emb f) k) : Ex (FB₂.emb f) k := by
  unfold Ex at h ⊢
  rw [orderTop_eq_of_hord (O := P.O) FB₂.emb FB₁.emb h₂ h₁ f]
  exact h

theorem RegPol.transfer {FB₁ FB₂ : TangentFlowBox ℂ FF N.D} (h₁ : OrderClause P FB₁)
    (h₂ : OrderClause P FB₂) {c dd : Fin 4 → N.L} {s n : ℕ} (h : RegPol FB₁.emb c dd s n) :
    RegPol FB₂.emb c dd s n :=
  ⟨h.1, ge_transfer N P h₁ h₂ h.2.1, ge_transfer N P h₁ h₂ h.2.2.1,
    ge_transfer N P h₁ h₂ h.2.2.2.1, ge_transfer N P h₁ h₂ h.2.2.2.2.1,
    ge_transfer N P h₁ h₂ h.2.2.2.2.2.1, ge_transfer N P h₁ h₂ h.2.2.2.2.2.2.1,
    ge_transfer N P h₁ h₂ h.2.2.2.2.2.2.2⟩

variable {N P}

set_option maxHeartbeats 1600000 in
/-- **Constant leading star ratios from a frame of the star centre.** -/
theorem star_const_of_regPol (hfg : IntermediateField.adjoin ℂ (Set.range N.x) = ⊤)
    {τ : N.L} (hT : P.T = {τ}) (hX : IsTangential P.O N.D) (σ : Equiv.Perm (Fin 4))
    {uP uM : N.L} (hu : uP * uM = 1) {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (FB₀ : TangentFlowBox ℂ FF N.D) (hord₀ : OrderClause P FB₀)
    (h : RegPol FB₀.emb (fun k => uM * pPlus N (σ k)) (fun k => uP * pMinus N (σ k)) s n ∨
      RegPol FB₀.emb (fun k => uP * pMinus N (σ k)) (fun k => uM * pPlus N (σ k)) s n)
    (ht : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 → Ge (FB₀.emb (N.r (edgeMap σ e))) (-(s : ℤ)))
    (hst : ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 → Ex (FB₀.emb (N.r (edgeMap σ e))) (n : ℤ)) :
    ∀ e f : Fin 6, (e = 2 ∨ e = 4 ∨ e = 5) → (f = 2 ∨ f = 4 ∨ f = 5) → ∃ c : ℂ,
      Ge (FB₀.emb (N.r (edgeMap σ e) - algebraMap ℂ N.L c * N.r (edgeMap σ f))) ((n : ℤ) + 1) := by
  classical
  -- every entry of both columns has a pole of order at most `2n`
  have hall : ∀ k, Ge (FB₀.emb (uM * pPlus N k)) (-((2 * n : ℕ) : ℤ)) ∧
      Ge (FB₀.emb (uP * pMinus N k)) (-((2 * n : ℕ) : ℤ)) := by
    intro k
    obtain ⟨j, rfl⟩ := σ.surjective k
    rcases h with h | h
    · exact ⟨((h.all j).1).mono (by omega), (h.all j).2⟩
    · exact ⟨(h.all j).2, ((h.all j).1).mono (by omega)⟩
  have hmem : ∀ ϖ : P.O, Irreducible ϖ → ∀ v : N.L, Ge (FB₀.emb v) (-((2 * n : ℕ) : ℤ)) →
      ∃ y : P.O, algebraMap P.O N.L y = algebraMap P.O N.L ϖ ^ (2 * n) * v := by
    intro ϖ hϖ v hv
    apply mem_of_orderTop_nonneg_of_hord FB₀.emb hord₀
    obtain ⟨k, hk, hk'⟩ := hord₀ ϖ hϖ.ne_zero
    have hk1 : k = 1 := by
      rw [IsDiscreteValuationRing.addVal_uniformizer hϖ] at hk
      exact_mod_cast hk.symm
    subst hk1
    have h1 : Ex (FB₀.emb (algebraMap P.O N.L ϖ)) 1 := hk'
    rw [map_mul, map_pow]
    exact ((ex_pow h1 (2 * n)).ge.mul hv).mono (by push_cast; omega)
  have hreg : ∀ FB : TangentFlowBox ℂ FF N.D,
      (∀ f : P.O, f ≠ 0 → ∃ k : ℕ, IsDiscreteValuationRing.addVal P.O f = k ∧
        (FB.emb (algebraMap P.O N.L f)).orderTop = ((k : ℤ) : WithTop ℤ)) →
      0 ≤ (HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM)).orderTop ∧
      0 ≤ (HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
        FB.emb (KX N uP uM)).orderTop := by
    intro FB hord
    have hz : HahnSeries.single FB.m (1 : FF) * HahnSeries.single (-FB.m) (1 : FF) = 1 := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
    have hXz : ∀ f : N.L, serD FB.d (FB.emb f) =
        HahnSeries.single FB.m (1 : FF) * FB.emb (N.D f) := by
      intro f
      rw [FB.emb_X_eq]
      linear_combination (-serD FB.d (FB.emb f)) * hz
    have hAX : HahnSeries.single FB.m (1 : FF) * FB.emb (AX N uP uM) =
        ∑ i, (FB.emb (uM * pPlus N (σ i)) * serD FB.d (FB.emb (uP * pMinus N (σ i))) -
          FB.emb (uP * pMinus N (σ i)) * serD FB.d (FB.emb (uM * pPlus N (σ i)))) := by
      rw [Equiv.sum_comp σ (fun k => FB.emb (uM * pPlus N k) *
        serD FB.d (FB.emb (uP * pMinus N k)) -
          FB.emb (uP * pMinus N k) * serD FB.d (FB.emb (uM * pPlus N k)))]
      have ht : ∀ k, HahnSeries.single FB.m (1 : FF) *
          FB.emb (uM * pPlus N k * N.D (uP * pMinus N k) -
            uP * pMinus N k * N.D (uM * pPlus N k)) =
          FB.emb (uM * pPlus N k) * serD FB.d (FB.emb (uP * pMinus N k)) -
            FB.emb (uP * pMinus N k) * serD FB.d (FB.emb (uM * pPlus N k)) := by
        intro k
        rw [hXz, hXz, map_sub, map_mul FB.emb (uM * pPlus N k), map_mul FB.emb (uP * pMinus N k)]
        ring
      unfold AX
      rw [map_sum, Fin.sum_univ_four, Fin.sum_univ_four]
      linear_combination ht 0 + ht 1 + ht 2 + ht 3
    have hKX : HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
        FB.emb (KX N uP uM) =
        ∑ i, serD FB.d (FB.emb (uM * pPlus N (σ i))) *
          serD FB.d (FB.emb (uP * pMinus N (σ i))) := by
      rw [Equiv.sum_comp σ (fun k => serD FB.d (FB.emb (uM * pPlus N k)) *
        serD FB.d (FB.emb (uP * pMinus N k)))]
      have ht : ∀ k, HahnSeries.single FB.m (1 : FF) * HahnSeries.single FB.m (1 : FF) *
          FB.emb (N.D (uM * pPlus N k) * N.D (uP * pMinus N k)) =
          serD FB.d (FB.emb (uM * pPlus N k)) * serD FB.d (FB.emb (uP * pMinus N k)) := by
        intro k
        rw [hXz, hXz, map_mul FB.emb (N.D (uM * pPlus N k))]
        ring
      unfold KX
      rw [map_sum, Fin.sum_univ_four, Fin.sum_univ_four]
      linear_combination ht 0 + ht 1 + ht 2 + ht 3
    have hsP : ∑ i, FB.emb (uM * pPlus N (σ i)) = 0 := by
      rw [← map_sum, ← Finset.mul_sum, Equiv.sum_comp σ (pPlus N), sum_pPlus, mul_zero, map_zero]
    have hsM : ∑ i, FB.emb (uP * pMinus N (σ i)) = 0 := by
      rw [← map_sum, ← Finset.mul_sum, Equiv.sum_comp σ (pMinus N), sum_pMinus, mul_zero,
        map_zero]
    rcases h with h | h
    · obtain ⟨h3, h0, h01, h02, d0, d1, d2, d3⟩ := h.transfer N P hord₀ hord
      obtain ⟨r1, r2⟩ := frame_regular FB.d (fun i => FB.emb (uM * pPlus N (σ i)))
        (fun i => FB.emb (uP * pMinus N (σ i))) (k := ((2 * n : ℕ) : ℤ))
        (by have h3' := congrArg FB.emb h3; rwa [map_one] at h3') hsP hsM h0
        (by rw [← map_sub]; exact h01.mono (by push_cast; omega))
        (by rw [← map_sub]; exact h02.mono (by push_cast; omega)) d0 d1 d2 d3
      rw [hAX, hKX]
      exact ⟨r1, r2⟩
    · obtain ⟨h3, h0, h01, h02, d0, d1, d2, d3⟩ := h.transfer N P hord₀ hord
      obtain ⟨r1, r2⟩ := frame_regular FB.d (fun i => FB.emb (uP * pMinus N (σ i)))
        (fun i => FB.emb (uM * pPlus N (σ i))) (k := ((2 * n : ℕ) : ℤ))
        (by have h3' := congrArg FB.emb h3; rwa [map_one] at h3') hsM hsP h0
        (by rw [← map_sub]; exact h01.mono (by push_cast; omega))
        (by rw [← map_sub]; exact h02.mono (by push_cast; omega)) d0 d1 d2 d3
      rw [hAX, hKX]
      constructor
      · have e : ∑ i, (FB.emb (uM * pPlus N (σ i)) * serD FB.d (FB.emb (uP * pMinus N (σ i))) -
            FB.emb (uP * pMinus N (σ i)) * serD FB.d (FB.emb (uM * pPlus N (σ i)))) =
            -∑ i, (FB.emb (uP * pMinus N (σ i)) * serD FB.d (FB.emb (uM * pPlus N (σ i))) -
              FB.emb (uM * pPlus N (σ i)) * serD FB.d (FB.emb (uP * pMinus N (σ i)))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]
        exact r1.neg
      · have e : ∑ i, serD FB.d (FB.emb (uM * pPlus N (σ i))) *
            serD FB.d (FB.emb (uP * pMinus N (σ i))) =
            ∑ i, serD FB.d (FB.emb (uP * pMinus N (σ i))) *
              serD FB.d (FB.emb (uM * pPlus N (σ i))) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [e]
        exact r2
  obtain ⟨FB, hFB, hord, -, T, E, Ei, hT1, -, -, hEE, hE0, hEi0, hTp, hTq⟩ :=
    exists_poleModel_of_frame N hfg P hT hX hu (2 * n)
      (fun ϖ hϖ k => hmem ϖ hϖ _ (hall k).1) (fun ϖ hϖ k => hmem ϖ hϖ _ (hall k).2) hreg
  have hCE : CriticalStarExclusion FB.toFlowCoeff := criticalStarExclusion _
  have gE : Ge E 0 := hE0
  have gEi : Ge Ei 0 := hEi0
  have ht' : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 → Ge ((T.relabel σ).rr e) (-(s : ℤ)) :=
    fun e he => by
      change Ge (T.rr (edgeMap σ e)) _
      rw [hT1]; exact ge_transfer N P hord₀ hord (ht e he)
  have hst' : ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 → Ex ((T.relabel σ).rr e) (n : ℤ) :=
    fun e he => by
      change Ex (T.rr (edgeMap σ e)) _
      rw [hT1]; exact ex_transfer N P hord₀ hord (hst e he)
  have hpp : ∀ i, (T.relabel σ).p i = E * FB.emb (uM * pPlus N (σ i)) := fun i => hTp (σ i)
  have hqq : ∀ i, (T.relabel σ).q i = Ei * FB.emb (uP * pMinus N (σ i)) := fun i => hTq (σ i)
  -- the divided decomposition and the star theorem
  obtain ⟨xx, hx2, hx4, hx5, hxx⟩ : ∃ xx : Fin 3 → PowerSeries FF,
      (T.relabel σ).rr 2 = ofPS (z ^ n * xx 0) ∧ (T.relabel σ).rr 4 = ofPS (z ^ n * xx 1) ∧
      (T.relabel σ).rr 5 = ofPS (z ^ n * xx 2) ∧
      ∀ i j, FB.d (ev (xx i) / ev (xx j)) = 0 := by
    rcases h with h | h
    · obtain ⟨h3, h0, h01, h02, d0, d1, d2, d3⟩ := h.transfer N P hord₀ hord
      exact (T.relabel σ).swap.star_ratio_const_of_orders hn hs hCE
        (by change Ge ((T.relabel σ).q 0) _; rw [hqq]; exact (gEi.mul d0).mono (by omega))
        (by change Ge ((T.relabel σ).q 1) _; rw [hqq]; exact (gEi.mul d1).mono (by omega))
        (by change Ge ((T.relabel σ).q 2) _; rw [hqq]; exact (gEi.mul d2).mono (by omega))
        (by change Ge ((T.relabel σ).q 3) _; rw [hqq]; exact (gEi.mul d3).mono (by omega))
        (by change Ge ((T.relabel σ).p 0) _; rw [hpp]; exact (gE.mul h0).mono (by omega))
        (by change Ge ((T.relabel σ).p 0 - (T.relabel σ).p 1) _
            rw [hpp, hpp, ← mul_sub, ← map_sub]; exact (gE.mul h01).mono (by omega))
        (by change Ge ((T.relabel σ).p 0 - (T.relabel σ).p 2) _
            rw [hpp, hpp, ← mul_sub, ← map_sub]; exact (gE.mul h02).mono (by omega))
        (ht' 0 (Or.inl rfl)) (ht' 1 (Or.inr (Or.inl rfl))) (ht' 3 (Or.inr (Or.inr rfl)))
        (hst' 2 (Or.inl rfl)).ge (hst' 4 (Or.inr (Or.inl rfl))).ge
        (hst' 5 (Or.inr (Or.inr rfl))).ge
    · obtain ⟨h3, h0, h01, h02, d0, d1, d2, d3⟩ := h.transfer N P hord₀ hord
      exact (T.relabel σ).star_ratio_const_of_orders hn hs hCE
        (by rw [hpp]; exact (gE.mul d0).mono (by omega))
        (by rw [hpp]; exact (gE.mul d1).mono (by omega))
        (by rw [hpp]; exact (gE.mul d2).mono (by omega))
        (by rw [hpp]; exact (gE.mul d3).mono (by omega))
        (by rw [hqq]; exact (gEi.mul h0).mono (by omega))
        (by rw [hqq, hqq, ← mul_sub, ← map_sub]; exact (gEi.mul h01).mono (by omega))
        (by rw [hqq, hqq, ← mul_sub, ← map_sub]; exact (gEi.mul h02).mono (by omega))
        (ht' 0 (Or.inl rfl)) (ht' 1 (Or.inr (Or.inl rfl))) (ht' 3 (Or.inr (Or.inr rfl)))
        (hst' 2 (Or.inl rfl)).ge (hst' 4 (Or.inr (Or.inl rfl))).ge
        (hst' 5 (Or.inr (Or.inr rfl))).ge
  have hidx : ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 →
      ∃ i : Fin 3, FB.emb (N.r (edgeMap σ e)) = ofPS (z ^ n * xx i) := by
    intro e he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, (hT1 _).symm.trans hx2⟩
    · exact ⟨1, (hT1 _).symm.trans hx4⟩
    · exact ⟨2, (hT1 _).symm.trans hx5⟩
  intro e f he hf
  obtain ⟨i, hi⟩ := hidx e he
  obtain ⟨j, hj⟩ := hidx f hf
  have hne : ev (xx j) ≠ 0 := by
    intro h0
    have h1 : Ex (FB.emb (N.r (edgeMap σ f))) (n : ℤ) := ex_transfer N P hord₀ hord (hst f hf)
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

section Coeff

variable {F : Type*} [Field F]

theorem ex_coeff_ne_zero {x : LaurentSeries F} {k : ℤ} (h : Ex x k) : x.coeff k ≠ 0 :=
  HahnSeries.coeff_orderTop_ne h

theorem ex_of_coeff_ne_zero {x : LaurentSeries F} {k : ℤ} (h : Ge x k) (hc : x.coeff k ≠ 0) :
    Ex x k :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) h

theorem ge_coeff_eq_zero {x : LaurentSeries F} {k l : ℤ} (h : Ge x l) (hk : k < l) :
    x.coeff k = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hk) h)

theorem ge_eq_single_mul {x : LaurentSeries F} {k : ℤ} (h : Ge x k) :
    ∃ g : PowerSeries F, x = HahnSeries.single k (1 : F) * HahnSeries.ofPowerSeries ℤ F g := by
  obtain ⟨g, hg⟩ := h.exists_single_mul
  refine ⟨g, ?_⟩
  have h1 : HahnSeries.single k (1 : F) * HahnSeries.single (-k) (1 : F) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
  rw [← hg, ← mul_assoc, h1, one_mul]

theorem coeff_single_mul_ofPS (k : ℤ) (g : PowerSeries F) :
    (HahnSeries.single k (1 : F) * HahnSeries.ofPowerSeries ℤ F g).coeff k =
      PowerSeries.constantCoeff g := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : F))
    (x := HahnSeries.ofPowerSeries ℤ F g) (a := 0) (b := k)
  rw [zero_add, one_mul, coeff_zero_ofPowerSeries] at h
  exact h

theorem ge_coeff_mul {x y : LaurentSeries F} {k l : ℤ} (hx : Ge x k) (hy : Ge y l) :
    (x * y).coeff (k + l) = x.coeff k * y.coeff l := by
  obtain ⟨g, rfl⟩ := ge_eq_single_mul hx
  obtain ⟨g', rfl⟩ := ge_eq_single_mul hy
  have e : HahnSeries.single k (1 : F) * HahnSeries.ofPowerSeries ℤ F g *
      (HahnSeries.single l (1 : F) * HahnSeries.ofPowerSeries ℤ F g') =
      HahnSeries.single (k + l) (1 : F) * HahnSeries.ofPowerSeries ℤ F (g * g') := by
    have hs : HahnSeries.single (k + l) (1 : F) =
        HahnSeries.single k (1 : F) * HahnSeries.single l (1 : F) := by
      rw [HahnSeries.single_mul_single, mul_one]
    rw [hs, map_mul]; ring
  rw [e, coeff_single_mul_ofPS, coeff_single_mul_ofPS, coeff_single_mul_ofPS, map_mul]

end Coeff

/-- Two elements whose squares are constant multiples of the same element have a constant
ratio. -/
theorem ratio_const_of_sq {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]
    (P : FlowCoeff C F) {x y w : F} {k l : C}
    (hx : x ^ 2 = algebraMap C F k * w) (hy : y ^ 2 = algebraMap C F l * w) (hy0 : y ≠ 0) :
    ∃ c : C, x = algebraMap C F c * y := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hw : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    exact hy0 ((pow_eq_zero_iff two_ne_zero).mp hy)
  have hl : algebraMap C F l ≠ 0 := by
    intro h
    rw [h, zero_mul] at hy
    exact hy0 ((pow_eq_zero_iff two_ne_zero).mp hy)
  have hsq : (x / y) ^ 2 = algebraMap C F (k / l) := by
    rw [div_pow, hx, hy, map_div₀]
    field_simp
  have hd := congrArg P.d hsq
  rw [P.d.map_algebraMap, sq, P.d.leibniz, smul_eq_mul] at hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h3 : (x / y) * P.d (x / y) = 0 := by
    have h4 : 2 * ((x / y) * P.d (x / y)) = 0 := by linear_combination hd
    exact (mul_eq_zero.mp h4).resolve_left h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact ⟨0, by rw [map_zero, zero_mul]; exact (div_eq_zero_iff.mp h).resolve_right hy0⟩
  · obtain ⟨c, hc⟩ := P.const _ h
    exact ⟨c, by rw [hc]; field_simp⟩

theorem regPol_of_starFrame {L : Type*} [Field L] (φ : L →+* LaurentSeries FF) (a b : Fin 4 → L)
    {s n : ℕ} (h : StarFrame (fun i => φ (a i)) (fun i => φ (b i)) s n) :
    RegPol φ (fun k => (a 3)⁻¹ * a k) (fun k => a 3 * b k) s n := by
  obtain ⟨h3, x0, x01, x02, y0, y1, y2, y3⟩ := h
  have ha3 : a 3 ≠ 0 := fun h0 => h3 (by change φ (a 3) = 0; rw [h0, map_zero])
  have e : ∀ k, φ ((a 3)⁻¹ * a k) = φ (a k) / φ (a 3) := fun k => by
    rw [map_mul, map_inv₀, div_eq_mul_inv]
    exact mul_comm (φ (a 3))⁻¹ (φ (a k))
  refine ⟨inv_mul_cancel₀ ha3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Ge (φ ((a 3)⁻¹ * a 0)) 0
    rw [e]; exact x0
  · change Ge (φ ((a 3)⁻¹ * a 0 - (a 3)⁻¹ * a 1)) _
    rw [map_sub, e, e]; exact x01
  · change Ge (φ ((a 3)⁻¹ * a 0 - (a 3)⁻¹ * a 2)) _
    rw [map_sub, e, e]; exact x02
  · change Ge (φ (a 3 * b 0)) _
    rw [map_mul]; exact y0
  · change Ge (φ (a 3 * b 1)) _
    rw [map_mul]; exact y1
  · change Ge (φ (a 3 * b 2)) _
    rw [map_mul]; exact y2
  · change Ge (φ (a 3 * b 3)) _
    rw [map_mul]; exact y3

theorem swap_star : ∀ (v : Fin 4) (e : Fin 6),
    (v = (sqDistPair (edgeMap (Equiv.swap 3 v) e)).1 ∨
      v = (sqDistPair (edgeMap (Equiv.swap 3 v) e)).2) ↔ (e = 2 ∨ e = 4 ∨ e = 5) := by
  decide

theorem edge_cases : ∀ e : Fin 6, (e = 0 ∨ e = 1 ∨ e = 3) ∨ (e = 2 ∨ e = 4 ∨ e = 5) := by
  decide

theorem tri_sq {C F : Type*} [Field C] [Field F] [Algebra C F] {b2 b4 b5 : F}
    (hs : b2 ^ 2 + b4 ^ 2 + b5 ^ 2 = 0) (h : b2 ^ 2 = b4 ^ 2) :
    ∃ w : F, b2 ^ 2 = algebraMap C F 1 * w ∧ b4 ^ 2 = algebraMap C F 1 * w ∧
      b5 ^ 2 = algebraMap C F (-2) * w :=
  ⟨b2 ^ 2, by rw [map_one, one_mul], by rw [map_one, one_mul, h], by
    rw [map_neg, map_ofNat]; linear_combination hs + h⟩

set_option maxHeartbeats 1600000 in
/-- **The universal `hStar'`** (TeX Sections 4.9-4.10) for the real surface model. -/
theorem infiniteStarExclusion : InfiniteStarExclusion := by
  intro M P FB Nn ctx hstar hzeros
  obtain ⟨hX, -, -, -, -, hord, hN, hmin, e₁, f₁, hcf, hcd⟩ := ctx
  obtain ⟨v, hv⟩ := hstar
  obtain ⟨f', g', -, -, hf0, -⟩ := hzeros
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
  -- relabelling: star centre `3`
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ = Equiv.swap 3 v := ⟨_, rfl⟩
  have hst : ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 →
      (FB.emb (M.core.r (edgeMap σ e))⁻¹).order = Nn := fun e he =>
    (hv _).mpr (by rw [hσ]; exact (swap_star v e).mpr he)
  have htr : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 →
      Nn + 1 ≤ (FB.emb (M.core.r (edgeMap σ e))⁻¹).order := fun e he => by
    have h1 : ¬(e = 2 ∨ e = 4 ∨ e = 5) := by rcases he with rfl | rfl | rfl <;> decide
    have h2 : (FB.emb (M.core.r (edgeMap σ e))⁻¹).order ≠ Nn := fun h =>
      h1 ((swap_star v e).mp (by rw [← hσ]; exact (hv _).mp h))
    have := hmin (edgeMap σ e)
    omega
  have hsurj : ∀ e' : Fin 6, ∃ e, edgeMap σ e = e' := (edgeMap_bijective σ).surjective
  have hstar_of : ∀ e' : Fin 6, (FB.emb (M.core.r e')⁻¹).order = Nn →
      ∃ e, (e = 2 ∨ e = 4 ∨ e = 5) ∧ edgeMap σ e = e' := by
    intro e' he'
    obtain ⟨e, rfl⟩ := hsurj e'
    rcases edge_cases e with h | h
    · have := htr e h; omega
    · exact ⟨e, h, rfl⟩
  have hρst : ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 →
      Ex (FB.emb (M.core.r (edgeMap σ e))) (n : ℤ) := fun e he =>
    (hρo _).cast (by rw [hst e he]; omega)
  by_cases hgen : Ex ((FB.emb (M.core.r (edgeMap σ 2)))⁻¹ ^ 2 -
        (FB.emb (M.core.r (edgeMap σ 4)))⁻¹ ^ 2) (-(2 * (n : ℤ))) ∧
      Ex ((FB.emb (M.core.r (edgeMap σ 2)))⁻¹ ^ 2 -
        (FB.emb (M.core.r (edgeMap σ 5)))⁻¹ ^ 2) (-(2 * (n : ℤ))) ∧
      Ex ((FB.emb (M.core.r (edgeMap σ 4)))⁻¹ ^ 2 -
        (FB.emb (M.core.r (edgeMap σ 5)))⁻¹ ^ 2) (-(2 * (n : ℤ)))
  · -- generic leading star squares: frame of the star centre
    have hA : ∑ i, FB.emb (pPlus M.core (σ i)) = 0 := by
      rw [← map_sum, Equiv.sum_comp σ (pPlus M.core), sum_pPlus, map_zero]
    have hB : ∑ i, FB.emb (pMinus M.core (σ i)) = 0 := by
      rw [← map_sum, Equiv.sum_comp σ (pMinus M.core), sum_pMinus, map_zero]
    have hI : ∑ i, FB.emb (pPlus M.core (σ i)) * FB.emb (pMinus M.core (σ i)) = 1 := by
      have h1 : ∀ i, FB.emb (pPlus M.core (σ i)) * FB.emb (pMinus M.core (σ i)) =
          FB.emb ((fun j => pPlus M.core j * pMinus M.core j) (σ i)) :=
        fun i => (map_mul _ _ _).symm
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum,
        Equiv.sum_comp σ (fun j => pPlus M.core j * pMinus M.core j), sum_pPlus_mul_pMinus,
        map_one]
    have hZ0 : ∀ e : Fin 6, FB.emb (M.core.r e) ^ 2 *
        ((FB.emb (pPlus M.core (sqDistPair e).2) - FB.emb (pPlus M.core (sqDistPair e).1)) *
          (FB.emb (pMinus M.core (sqDistPair e).2) -
            FB.emb (pMinus M.core (sqDistPair e).1))) = 1 := by
      intro e
      rw [← map_sub, ← map_sub, ← map_mul, ← Z_eq, ← map_pow, ← map_mul, mul_comm,
        M.core.hZr_inv, map_one]
    have hZ := relabel_sq σ (fun e => FB.emb (M.core.r e)) (fun i => FB.emb (pPlus M.core i))
      (fun i => FB.emb (pMinus M.core i)) hZ0
    have hU : Ge (∑ e, FB.emb (M.core.r (edgeMap σ e))) 0 := by
      have e1 := relabel_sum σ (fun e => FB.emb (M.core.r e))
      beta_reduce at e1
      rw [e1, ← map_sum, M.core.hr_sum, FB.emb_const, ← HahnSeries.ofPowerSeries_C]
      exact Ge.ofPS _
    have tt : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 →
        Ge (FB.emb (M.core.r (edgeMap σ e)))⁻¹ (-(n : ℤ) + 1) := fun e he => by
      rw [← map_inv₀]
      exact (hRo _).ge.mono (by have := htr e he; omega)
    have hz : ¬(Ge (FB.emb (M.core.r (edgeMap σ 0))) 0 ∧ Ge (FB.emb (M.core.r (edgeMap σ 1))) 0 ∧
        Ge (FB.emb (M.core.r (edgeMap σ 3))) 0) := by
      rintro ⟨z0, z1, z3⟩
      obtain ⟨e0, he0⟩ := hsurj f'
      rcases edge_cases e0 with h | h
      · have hneg := hρo (edgeMap σ e0)
        rw [he0] at hneg
        have hge : Ge (FB.emb (M.core.r f')) 0 := by
          rw [← he0]
          rcases h with rfl | rfl | rfl
          · exact z0
          · exact z1
          · exact z3
        have := hneg.le_of_ge hge
        omega
      · have := hst e0 h
        rw [he0] at this
        omega
    obtain ⟨s, hs, o0, o1, o3, hframe⟩ := star_frame
      (A := fun i => FB.emb (pPlus M.core (σ i))) (B := fun i => FB.emb (pMinus M.core (σ i)))
      (ρ := fun e => FB.emb (M.core.r (edgeMap σ e))) (n := n) hA hB hI hZ hU
      (hρst 2 (Or.inl rfl)) (hρst 4 (Or.inr (Or.inl rfl))) (hρst 5 (Or.inr (Or.inr rfl)))
      (tt 0 (Or.inl rfl)) (tt 1 (Or.inr (Or.inl rfl))) (tt 3 (Or.inr (Or.inr rfl))) hz
      hgen.1 hgen.2.1 hgen.2.2
    have htS : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 →
        Ge (FB.emb (M.core.r (edgeMap σ e))) (-(s : ℤ)) := by
      intro e he
      rcases he with rfl | rfl | rfl
      · exact o0.ge
      · exact o1.ge
      · exact o3.ge
    have hconst : ∀ e f : Fin 6, (e = 2 ∨ e = 4 ∨ e = 5) → (f = 2 ∨ f = 4 ∨ f = 5) → ∃ c : ℂ,
        Ge (FB.emb (M.core.r (edgeMap σ e) - algebraMap ℂ M.core.L c * M.core.r (edgeMap σ f)))
          ((n : ℤ) + 1) := by
      rcases hframe with hfr | hfr
      · have hne : pPlus M.core (σ 3) ≠ 0 := fun h0 => hfr.1 (by
          change FB.emb (pPlus M.core (σ 3)) = 0; rw [h0, map_zero])
        exact star_const_of_regPol M.core_fg hT hX σ (mul_inv_cancel₀ hne) hn hs FB hord
          (Or.inl (regPol_of_starFrame FB.emb (fun k => pPlus M.core (σ k))
            (fun k => pMinus M.core (σ k)) hfr)) htS hρst
      · have hne : pMinus M.core (σ 3) ≠ 0 := fun h0 => hfr.1 (by
          change FB.emb (pMinus M.core (σ 3)) = 0; rw [h0, map_zero])
        exact star_const_of_regPol M.core_fg hT hX σ (inv_mul_cancel₀ hne) hn hs FB hord
          (Or.inr (regPol_of_starFrame FB.emb (fun k => pMinus M.core (σ k))
            (fun k => pPlus M.core (σ k)) hfr)) htS hρst
    intro e f he hf
    obtain ⟨e0, he0, rfl⟩ := hstar_of e he
    obtain ⟨f0, hf0', rfl⟩ := hstar_of f hf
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
  · -- two leading star squares coincide: all leading squares are proportional with constant ratios
    have hsq : ∀ e, (FB.emb (M.core.r e)⁻¹ ^ 2).coeff (Nn + Nn) =
        (FB.emb (M.core.r e)⁻¹).coeff Nn ^ 2 := by
      intro e
      rw [sq, sq]
      exact ge_coeff_mul (hRge e) (hRge e)
    have hsum : ∑ e, (FB.emb (M.core.r e)⁻¹).coeff Nn ^ 2 = 0 := by
      have h := congrArg FB.emb (infinite_model_hyps M.core).2.2.1
      rw [map_sum, FB.emb_const] at h
      simp only [map_pow] at h
      have hc := congrArg (fun x => x.coeff (Nn + Nn)) h
      simp only [HahnSeries.coeff_sum, hsq] at hc
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at hc
      exact hc
    have hsum' := (relabel_sum σ (fun e => (FB.emb (M.core.r e)⁻¹).coeff Nn ^ 2)).trans hsum
    beta_reduce at hsum'
    have hzero : ∀ e : Fin 6, e = 0 ∨ e = 1 ∨ e = 3 →
        (FB.emb (M.core.r (edgeMap σ e))⁻¹).coeff Nn = 0 := fun e he =>
      ge_coeff_eq_zero (hRo _).ge (by have := htr e he; omega)
    rw [Fin.sum_univ_six, hzero 0 (Or.inl rfl), hzero 1 (Or.inr (Or.inl rfl)),
      hzero 3 (Or.inr (Or.inr rfl))] at hsum'
    have hs3 : (FB.emb (M.core.r (edgeMap σ 2))⁻¹).coeff Nn ^ 2 +
        (FB.emb (M.core.r (edgeMap σ 4))⁻¹).coeff Nn ^ 2 +
        (FB.emb (M.core.r (edgeMap σ 5))⁻¹).coeff Nn ^ 2 = 0 := by
      linear_combination hsum'
    have hng : ∀ i j : Fin 6, ¬Ex ((FB.emb (M.core.r (edgeMap σ i)))⁻¹ ^ 2 -
        (FB.emb (M.core.r (edgeMap σ j)))⁻¹ ^ 2) (-(2 * (n : ℤ))) →
        (FB.emb (M.core.r (edgeMap σ i))⁻¹).coeff Nn ^ 2 =
          (FB.emb (M.core.r (edgeMap σ j))⁻¹).coeff Nn ^ 2 := by
      intro i j h
      by_contra hne
      apply h
      have e2 : -(2 * (n : ℤ)) = Nn + Nn := by omega
      rw [e2, ← map_inv₀, ← map_inv₀]
      refine ex_of_coeff_ne_zero ?_ ?_
      · rw [sq, sq]
        exact ((hRge _).mul (hRge _)).sub ((hRge _).mul (hRge _))
      · rw [HahnSeries.coeff_sub, hsq, hsq]
        exact sub_ne_zero.mpr hne
    obtain ⟨w, hk⟩ : ∃ w : FF, ∀ e : Fin 6, e = 2 ∨ e = 4 ∨ e = 5 → ∃ k : ℂ,
        (FB.emb (M.core.r (edgeMap σ e))⁻¹).coeff Nn ^ 2 = algebraMap ℂ FF k * w := by
      by_cases g1 : Ex ((FB.emb (M.core.r (edgeMap σ 2)))⁻¹ ^ 2 -
          (FB.emb (M.core.r (edgeMap σ 4)))⁻¹ ^ 2) (-(2 * (n : ℤ)))
      · by_cases g2 : Ex ((FB.emb (M.core.r (edgeMap σ 2)))⁻¹ ^ 2 -
            (FB.emb (M.core.r (edgeMap σ 5)))⁻¹ ^ 2) (-(2 * (n : ℤ)))
        · have g3 : ¬Ex ((FB.emb (M.core.r (edgeMap σ 4)))⁻¹ ^ 2 -
              (FB.emb (M.core.r (edgeMap σ 5)))⁻¹ ^ 2) (-(2 * (n : ℤ))) :=
            fun g3 => hgen ⟨g1, g2, g3⟩
          have hs' : (FB.emb (M.core.r (edgeMap σ 4))⁻¹).coeff Nn ^ 2 +
              (FB.emb (M.core.r (edgeMap σ 5))⁻¹).coeff Nn ^ 2 +
              (FB.emb (M.core.r (edgeMap σ 2))⁻¹).coeff Nn ^ 2 = 0 := by
            linear_combination hs3
          obtain ⟨w, h4, h5, h2⟩ := tri_sq (C := ℂ) hs' (hng 4 5 g3)
          refine ⟨w, fun e he => ?_⟩
          rcases he with rfl | rfl | rfl
          · exact ⟨_, h2⟩
          · exact ⟨_, h4⟩
          · exact ⟨_, h5⟩
        · have hs' : (FB.emb (M.core.r (edgeMap σ 2))⁻¹).coeff Nn ^ 2 +
              (FB.emb (M.core.r (edgeMap σ 5))⁻¹).coeff Nn ^ 2 +
              (FB.emb (M.core.r (edgeMap σ 4))⁻¹).coeff Nn ^ 2 = 0 := by
            linear_combination hs3
          obtain ⟨w, h2, h5, h4⟩ := tri_sq (C := ℂ) hs' (hng 2 5 g2)
          refine ⟨w, fun e he => ?_⟩
          rcases he with rfl | rfl | rfl
          · exact ⟨_, h2⟩
          · exact ⟨_, h4⟩
          · exact ⟨_, h5⟩
      · obtain ⟨w, h2, h4, h5⟩ := tri_sq (C := ℂ) hs3 (hng 2 4 g1)
        refine ⟨w, fun e he => ?_⟩
        rcases he with rfl | rfl | rfl
        · exact ⟨_, h2⟩
        · exact ⟨_, h4⟩
        · exact ⟨_, h5⟩
    intro e f he hf
    obtain ⟨e0, he0, rfl⟩ := hstar_of e he
    obtain ⟨f0, hf0', rfl⟩ := hstar_of f hf
    obtain ⟨k, hk1⟩ := hk e0 he0
    obtain ⟨l, hl1⟩ := hk f0 hf0'
    exact ratio_const_of_sq FB.toFlowCoeff hk1 hl1
      (ex_coeff_ne_zero ((hRo _).cast (hst f0 hf0')))

/-- **`HInf` modulo the four-pole adjacent case only**: `InfiniteShapeLocalExclusions` (R3 of
`Saari.EqualMassDimTwo.Closure`) from the single named hypothesis `InfiniteFourAdjExclusion` (TeX 4.8). -/
theorem infiniteShapeLocalExclusions_of_fourAdj (hF : InfiniteFourAdjExclusion) :
    InfiniteShapeLocalExclusions :=
  infiniteShapeLocalExclusions_of_split infiniteStarExclusion hF

end DimTwoPoleStar
end Saari.EqualMass
