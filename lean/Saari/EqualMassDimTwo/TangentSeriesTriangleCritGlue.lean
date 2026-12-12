import Saari.EqualMassDimTwo.TangentSeriesTriangleCritMain
import Saari.EqualMassDimTwo.TangentSeriesTriangleCritAng
import Saari.EqualMassDimTwo.Closure

/-!
# Equal-Mass (`no_dim_two`): pattern `A`, unconditional (`0 sorry`)

TeX Section 4.12 completed: the critical case `δ = 0` (`TriCore.crit_false`) needs the
angular-momentum bound `AngBound` of the inertial model, which holds for every inertial model on a
flow box of the surface model (`DimTwoInertial.angular_sq`).  Hence
`DimTwoClosure.finitePatternExclusion_A_unconditional : FinitePatternExclusion PatternA`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section CritGlue

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F

omit [CharZero C] [Algebra C F] in
theorem X_pow_dvd_of_orderTop {f : PowerSeries F} {k : ℕ}
    (h : (((k : ℕ) : ℤ) : WithTop ℤ) ≤ (ofPS f).orderTop) : ∃ V : PowerSeries F, f = z ^ k * V := by
  have hd : (z ^ k : PowerSeries F) ∣ f := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have h1 : (ofPS f).coeff (n : ℤ) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)
    rwa [HahnSeries.ofPowerSeries_apply_coeff] at h1
  exact hd

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- **angular-momentum bound** of an inertial model: `∑ (p Dq - q Dp) = O(z^m)`. -/
def AngBound : Prop :=
  ((m : ℤ) : WithTop ℤ) ≤
    (∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i))).orderTop

omit [CharZero C] in
theorem angBound_relabel (σ : Equiv.Perm (Fin 4)) : (T.relabel σ).AngBound ↔ T.AngBound := by
  unfold AngBound
  have e : ∑ i, ((T.relabel σ).p i * serD P.d ((T.relabel σ).q i) -
      (T.relabel σ).q i * serD P.d ((T.relabel σ).p i)) =
      ∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)) :=
    Equiv.sum_comp σ (fun i => T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i))
  rw [e]

omit [CharZero C] in
theorem angBound_swap : T.swap.AngBound ↔ T.AngBound := by
  unfold AngBound
  have e : ∑ i, (T.swap.p i * serD P.d (T.swap.q i) - T.swap.q i * serD P.d (T.swap.p i)) =
      -∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show T.q i * serD P.d (T.p i) - T.p i * serD P.d (T.q i) = _
    ring
  rw [e, HahnSeries.orderTop_neg]

omit [CharZero C] in
/-- the bound from the squared angular momentum `(∑ p Dq)² = z^{2m} a`. -/
theorem angBound_of_sq (a : F)
    (h : (∑ i, T.p i * serD P.d (T.q i)) ^ 2 =
      HahnSeries.single (2 * m) (1 : F) * HahnSeries.C a) : T.AngBound := by
  have hsum : ∑ i, (T.p i * serD P.d (T.q i) + T.q i * serD P.d (T.p i)) = 0 := by
    have e := congrArg (serD P.d) T.hinertia
    rw [map_sum, Derivation.map_one_eq_zero] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hΛ : ∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)) =
      2 * ∑ i, T.p i * serD P.d (T.q i) := by
    rw [Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib] at hsum
    linear_combination -hsum
  unfold AngBound
  rw [hΛ]
  generalize (∑ i, T.p i * serD P.d (T.q i)) = S at h
  by_contra hlt
  rw [not_le] at hlt
  have h4 : (2 * S) * (2 * S) = HahnSeries.single (2 * m) (1 : F) * HahnSeries.C (4 * a) := by
    rw [map_mul, map_ofNat]
    linear_combination 4 * h
  have ho := congrArg HahnSeries.orderTop h4
  rw [HahnSeries.orderTop_mul (2 * S) (2 * S),
    HahnSeries.orderTop_mul (HahnSeries.single (2 * m) (1 : F)) (HahnSeries.C (4 * a)),
    HahnSeries.orderTop_single one_ne_zero] at ho
  have h0 : (0 : WithTop ℤ) ≤ (HahnSeries.C (4 * a) : LaurentSeries F).orderTop :=
    HahnSeries.orderTop_single_le
  have hne : (2 * S).orderTop ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hk] at ho hlt
  have hkm : k < m := by exact_mod_cast hlt
  have h1 : ((2 * m : ℤ) : WithTop ℤ) ≤ ((k + k : ℤ) : WithTop ℤ) := by
    rw [WithTop.coe_add, ho]
    exact le_add_of_nonneg_right h0
  have h2 : 2 * m ≤ k + k := by exact_mod_cast h1
  omega

variable [IsAlgClosed C]

/-- **Section 4.12 for a fixed labelling**, all cases: triangle `{0,1,2}` (poles of `rr 0`,
`rr 1`, `rr 3` only), distinct limiting plus coordinates, with the angular-momentum bound. -/
theorem triangle_fixed_crit (hvar : T.VarZ) (hang : T.AngBound)
    (hp0 : (T.rr 0).orderTop < 0) (hp1 : (T.rr 1).orderTop < 0) (hp3 : (T.rr 3).orderTop < 0)
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h01 : T.Pc 1 - T.Pc 0 ≠ 0) (h02 : T.Pc 2 - T.Pc 0 ≠ 0) (h12 : T.Pc 2 - T.Pc 1 ≠ 0) :
    False := by
  obtain ⟨n0, hn0, hr0⟩ := T.exists_pole_order hp0
  obtain ⟨n1, hn1, hr1⟩ := T.exists_pole_order hp1
  obtain ⟨n3, hn3, hr3⟩ := T.exists_pole_order hp3
  obtain ⟨e01, e13⟩ := T.tri_orders hr0 hr1 hr3 hn0 hn1 hn3 hext h01 h02 h12
  subst e01
  subst e13
  rcases lt_or_ge (2 * m) (3 * (n0 : ℤ)) with hneg | hpos
  · exact (T.triangleLeading_of_neg hn0 hr0 hr1 hr3 hext h01 h02 hneg).false
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = 2 * m - 3 * (n0 : ℤ) :=
      ⟨(2 * m - 3 * (n0 : ℤ)).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hv : ∀ {b : ℕ} (K : TriCore P n0 0 0 b), (∀ i, ofPS (K.pp i) = T.p i) →
        ¬ ∀ i, P.d (ev (K.pp i)) = 0 := by
      intro b K hp hc
      have hPc : ∀ i, P.d (T.Pc i) = 0 := fun i => by rw [← T.ev_eq_Pc (hp i)]; exact hc i
      have hM1 : T.Mc 1 = T.Mc 0 := T.Mc_eq_of_pole 0 hp0 h01
      have hM2 : T.Mc 2 = T.Mc 0 := T.Mc_eq_of_pole 1 hp1 h02
      exact hvar.not_const ⟨hPc, T.Mc_const_of_Pc_const hM1 hM2 (hPc 3)⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · obtain ⟨K, hp, hq⟩ := T.exists_triCore (ℓ := 0) hn0 hr0 hr1 hr3 hext 0 0
        (by push_cast; omega)
      refine K.crit_false ?_ ?_ ?_ ?_ (hv K hp)
      · apply X_pow_dvd_of_orderTop
        have e : ofPS (K.pp 0 * psD P.d (K.qq 0) - K.qq 0 * psD P.d (K.pp 0) +
            (K.pp 1 * psD P.d (K.qq 1) - K.qq 1 * psD P.d (K.pp 1)) +
            (K.pp 2 * psD P.d (K.qq 2) - K.qq 2 * psD P.d (K.pp 2)) +
            (K.pp 3 * psD P.d (K.qq 3) - K.qq 3 * psD P.d (K.pp 3))) =
            ∑ i, (T.p i * serD P.d (T.q i) - T.q i * serD P.d (T.p i)) := by
          rw [Fin.sum_univ_four]
          simp only [map_add, map_sub, map_mul, ← serD_ofPowerSeries, hp, hq]
        rw [e]
        have hm : ((n0 + 1 : ℕ) : ℤ) ≤ m := by push_cast at hb ⊢; omega
        exact le_trans (WithTop.coe_le_coe.mpr hm) hang
      · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h01
      · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h02
      · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 1)]; exact h12
    · obtain ⟨K, hp, -⟩ := T.exists_triCore (ℓ := 0) hn0 hr0 hr1 hr3 hext 0 b
        (by push_cast; omega)
      refine K.high_pos_false hb0 ?_ ?_ ?_ (hv K hp)
      · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h01
      · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h02
      · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 1)]; exact h12

/-- Section 4.12 for bodies `i, j, k` sharing the limiting minus coordinate. -/
theorem triangle_labelled_crit (hvar : T.VarZ) (hang : T.AngBound) (i j k l : Fin 4)
    (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hM1 : T.Mc i = T.Mc j) (hM2 : T.Mc i = T.Mc k)
    (hMl : T.Mc i ≠ T.Mc l ∧ T.Mc j ≠ T.Mc l ∧ T.Mc k ≠ T.Mc l)
    (hP : T.Pc i ≠ T.Pc j ∧ T.Pc i ≠ T.Pc k ∧ T.Pc j ≠ T.Pc k)
    (hPl : T.Pc i ≠ T.Pc l ∧ T.Pc j ≠ T.Pc l ∧ T.Pc k ≠ T.Pc l) : False := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  have P0 : (T.relabel σ).Pc 0 = T.Pc i := by rw [relabel_Pc, s0]
  have P1 : (T.relabel σ).Pc 1 = T.Pc j := by rw [relabel_Pc, s1]
  have P2 : (T.relabel σ).Pc 2 = T.Pc k := by rw [relabel_Pc, s2]
  have P3 : (T.relabel σ).Pc 3 = T.Pc l := by rw [relabel_Pc, s3]
  have M0 : (T.relabel σ).Mc 0 = T.Mc i := by rw [relabel_Mc, s0]
  have M1 : (T.relabel σ).Mc 1 = T.Mc j := by rw [relabel_Mc, s1]
  have M2 : (T.relabel σ).Mc 2 = T.Mc k := by rw [relabel_Mc, s2]
  have M3 : (T.relabel σ).Mc 3 = T.Mc l := by rw [relabel_Mc, s3]
  have pole : ∀ e : Fin 6, (T.relabel σ).Mc (sqDistPair e).2 = (T.relabel σ).Mc (sqDistPair e).1 →
      ((T.relabel σ).rr e).orderTop < 0 := by
    intro e h
    rw [(T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs, h, sub_self, mul_zero]
  have reg : ∀ e : Fin 6,
      (T.relabel σ).Pc (sqDistPair e).2 ≠ (T.relabel σ).Pc (sqDistPair e).1 →
      (T.relabel σ).Mc (sqDistPair e).2 ≠ (T.relabel σ).Mc (sqDistPair e).1 →
      0 ≤ ((T.relabel σ).rr e).orderTop := by
    intro e h1 h2
    by_contra hlt
    rw [not_le, (T.relabel σ).pole_iff_coeff, (T.relabel σ).coeff_Zs] at hlt
    rcases mul_eq_zero.mp hlt with h | h
    · exact h1 (sub_eq_zero.mp h)
    · exact h2 (sub_eq_zero.mp h)
  refine (T.relabel σ).triangle_fixed_crit ((T.varZ_relabel σ).mpr hvar)
    ((T.angBound_relabel σ).mpr hang)
    (pole 0 ?_) (pole 1 ?_) (pole 3 ?_) ?_ ?_ ?_ ?_
  · show (T.relabel σ).Mc 1 = (T.relabel σ).Mc 0
    rw [M0, M1]; exact hM1.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 0
    rw [M0, M2]; exact hM2.symm
  · show (T.relabel σ).Mc 2 = (T.relabel σ).Mc 1
    rw [M1, M2]; exact hM2.symm.trans hM1
  · intro e h0 h1 h3
    fin_cases e
    · exact absurd rfl h0
    · exact absurd rfl h1
    · refine reg 2 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 0
        rw [P0, P3]; exact hPl.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 0
        rw [M0, M3]; exact hMl.1.symm
    · exact absurd rfl h3
    · refine reg 4 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 1
        rw [P1, P3]; exact hPl.2.1.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 1
        rw [M1, M3]; exact hMl.2.1.symm
    · refine reg 5 ?_ ?_
      · show (T.relabel σ).Pc 3 ≠ (T.relabel σ).Pc 2
        rw [P2, P3]; exact hPl.2.2.symm
      · show (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 2
        rw [M2, M3]; exact hMl.2.2.symm
  · rw [P0, P1]; exact sub_ne_zero.mpr hP.1.symm
  · rw [P0, P2]; exact sub_ne_zero.mpr hP.2.1.symm
  · rw [P1, P2]; exact sub_ne_zero.mpr hP.2.2.symm

/-- Section 4.12 when the limiting MINUS coordinates carry the triangle. -/
theorem triangle_minus_crit [DecidableEq F] (hvar : T.VarZ) (hang : T.AngBound)
    (h3 : maskCount (eqMask T.Mc) = 3) (htr : IsTransMask (eqMask T.Mc))
    (h0 : maskCount (eqMask T.Pc) = 0) : False := by
  have hcM : maskOfCode (codeOfMask (eqMask T.Mc)) = eqMask T.Mc :=
    funext (maskOfCode_codeOfMask _)
  have hcP : maskOfCode (codeOfMask (eqMask T.Pc)) = eqMask T.Pc :=
    funext (maskOfCode_codeOfMask _)
  obtain ⟨i, j, k, l, hd, a1, a2, a3, a4, a5, a6⟩ :=
    tri_labels (codeOfMask (eqMask T.Mc)) (by rw [hcM]; exact h3) (by rw [hcM]; exact htr)
  rw [hcM] at a1 a2 a3 a4 a5 a6
  have hz := count_zero (codeOfMask (eqMask T.Pc)) (by rw [hcP]; exact h0)
  rw [hcP] at hz
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := hd
  rw [eqMask_edgeOfPair _ hij, decide_eq_true_iff] at a1
  rw [eqMask_edgeOfPair _ hik, decide_eq_true_iff] at a2
  rw [eqMask_edgeOfPair _ hil, decide_eq_false_iff_not] at a4
  rw [eqMask_edgeOfPair _ hjl, decide_eq_false_iff_not] at a5
  rw [eqMask_edgeOfPair _ hkl, decide_eq_false_iff_not] at a6
  have hPne : ∀ a b : Fin 4, a ≠ b → T.Pc a ≠ T.Pc b := by
    intro a b hab
    have := hz (edgeOfPair a b)
    rw [eqMask_edgeOfPair _ hab, decide_eq_false_iff_not] at this
    exact this
  exact T.triangle_labelled_crit hvar hang i j k l ⟨hij, hik, hil, hjk, hjl, hkl⟩ a1 a2 ⟨a4, a5, a6⟩
    ⟨hPne _ _ hij, hPne _ _ hik, hPne _ _ hjk⟩ ⟨hPne _ _ hil, hPne _ _ hjl, hPne _ _ hkl⟩

/-- **`hA` of `no_complementary_pole`** for an inertial tangential model (`P := T.Pc`,
`M := T.Mc`), from `VarZ` and the angular-momentum bound `AngBound` (no open case). -/
theorem hA_crit [DecidableEq F] (hvar : T.VarZ) (hang : T.AngBound) :
    PatternA (eqMask T.Pc) (eqMask T.Mc) → False := by
  rintro (⟨h3, htr, h0⟩ | ⟨h3, htr, h0⟩)
  · exact T.swap.triangle_minus_crit (T.varZ_swap.mpr hvar) (T.angBound_swap.mpr hang) h3 htr h0
  · exact T.triangle_minus_crit hvar hang h3 htr h0

end TangentInertialModel

end CritGlue

end DimTwoTangent

namespace DimTwoClosure

open DimTwoTangent DimTwoGraphs

/-- **Pattern `A` (TeX Section 4.12), unconditional**: an isolated nontrue triangle is impossible
at a tangential divisorial place of the surface model. -/
theorem finitePatternExclusion_A_unconditional : FinitePatternExclusion PatternA := by
  classical
  intro M P _ _ _ FB _ _ _ _ T hT hTU hvar _ hpat
  have hsq := DimTwoInertial.angular_sq M.core FB T hT hTU
  exact T.hA_crit hvar (T.angBound_of_sq _ hsq) hpat

end DimTwoClosure
end Saari.EqualMass
