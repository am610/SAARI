import Saari.EqualMassDimTwo.TangentSeriesFourAdjCore
import Saari.EqualMassDimTwo.TangentSeriesFourAdjPoint

/-!
# Equal-Mass (`no_dim_two`, D2.6): four maximal poles with adjacent zeros, the
coefficient-level exclusion on the divided series core (TeX Section 4.8) (`0 sorry`)

* `HTo H N f`: the coefficients of `f` through order `N` lie in the subring `H`; calculus
  (`HTo.div`, `HTo.sqrt`);
* `AdjCore.third`: the third-derivative comparison `z^s D³ G = z^j Y` (potential against Newton);
* `AdjCore.ext_mem`: coefficient continuation, the leading exterior potential lies in every
  d-stable subring closed under primitives which contains `β^{±1}` (TeX 4.2);
* `AdjCore.false`: no divided core with a varying ratio of leading pole squares exists.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset Polynomial

section HTo

variable {F : Type*} [Field F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- the coefficients through order `N` lie in `H`. -/
def HTo (H : Subring F) (N : ℕ) (f : PowerSeries F) : Prop :=
  ∀ i ≤ N, PowerSeries.coeff i f ∈ H

variable {H : Subring F} {N : ℕ} {f g : PowerSeries F}

theorem HTo.mono {M : ℕ} (h : HTo H N f) (hM : M ≤ N) : HTo H M f := fun i hi => h i (hi.trans hM)

theorem HTo.add (hf : HTo H N f) (hg : HTo H N g) : HTo H N (f + g) := fun i hi => by
  rw [map_add]; exact H.add_mem (hf i hi) (hg i hi)

theorem HTo.neg (hf : HTo H N f) : HTo H N (-f) := fun i hi => by
  rw [map_neg]; exact H.neg_mem (hf i hi)

theorem HTo.sub (hf : HTo H N f) (hg : HTo H N g) : HTo H N (f - g) := fun i hi => by
  rw [map_sub]; exact H.sub_mem (hf i hi) (hg i hi)

theorem HTo.mul (hf : HTo H N f) (hg : HTo H N g) : HTo H N (f * g) := fun i hi => by
  rw [PowerSeries.coeff_mul]
  refine H.sum_mem fun p hp => ?_
  have h1 : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact H.mul_mem (hf _ (by omega)) (hg _ (by omega))

theorem hto_one : HTo H N (1 : PowerSeries F) := fun i _ => by
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact H.one_mem
  · exact H.zero_mem

theorem hto_two : HTo H N (2 : PowerSeries F) := by
  rw [← one_add_one_eq_two]; exact hto_one.add hto_one

theorem HTo.pow (hf : HTo H N f) (k : ℕ) : HTo H N (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hto_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem hto_X_pow_mul (k : ℕ) (g : PowerSeries F)
    (h : ∀ i, i + k ≤ N → PowerSeries.coeff i g ∈ H) : HTo H N (z ^ k * g) := fun i hi => by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · exact h _ (by omega)
  · exact H.zero_mem

theorem coeff_X_mul_mem (i : ℕ) (q : PowerSeries F)
    (h : ∀ k, k + 1 ≤ i → PowerSeries.coeff k q ∈ H) : PowerSeries.coeff i (z * q) ∈ H := by
  cases i with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; exact H.zero_mem
  | succ i => rw [PowerSeries.coeff_succ_X_mul]; exact h i le_rfl

theorem exists_shift (b : PowerSeries F) : ∃ b' : PowerSeries F,
    b = z * b' + PowerSeries.C (ev b) ∧
      ∀ k, PowerSeries.coeff k b' = PowerSeries.coeff (k + 1) b :=
  ⟨_, PowerSeries.eq_X_mul_shift_add_const b, fun k => PowerSeries.coeff_mk _ _⟩

/-- division by a series whose constant coefficient is a unit of `H`. -/
theorem HTo.div {h : PowerSeries F} (hfg : f * g = h) {c : F} (hc : c ∈ H)
    (hcf : c * ev f = 1) : ∀ N, HTo H N f → HTo H N h → HTo H N g := by
  obtain ⟨f', hfd, hf'⟩ := exists_shift f
  have key : ∀ i, PowerSeries.coeff i g =
      c * (PowerSeries.coeff i h - PowerSeries.coeff i (z * (f' * g))) := by
    intro i
    have e : h = z * (f' * g) + PowerSeries.C (ev f) * g := by
      rw [← hfg]; conv_lhs => rw [hfd]
      ring
    rw [e, map_add, PowerSeries.coeff_C_mul]
    linear_combination (-(PowerSeries.coeff i g)) * hcf
  intro N
  induction N with
  | zero =>
    intro _ hh i hi
    rw [key]
    exact H.mul_mem hc (H.sub_mem (hh i hi) (coeff_X_mul_mem i _ fun k hk => by omega))
  | succ N ih =>
    intro hf hh i hi
    rw [key]
    refine H.mul_mem hc (H.sub_mem (hh i hi) (coeff_X_mul_mem i _ fun k hk => ?_))
    have hg : HTo H N g := ih (hf.mono (Nat.le_succ N)) (hh.mono (Nat.le_succ N))
    have hf'N : HTo H N f' := fun l hl => by rw [hf']; exact hf _ (by omega)
    exact (hf'N.mul hg) k (by omega)

/-- square roots with a unit constant coefficient. -/
theorem HTo.sqrt {b T : PowerSeries F} (hb : b * b = T) {c : F} (hc : c ∈ H)
    (hcb : c * (2 * ev b) = 1) (hb0 : ev b ∈ H) : ∀ N, HTo H N T → HTo H N b := by
  obtain ⟨b', hbd, hb'⟩ := exists_shift b
  have key : ∀ i, PowerSeries.coeff (i + 1) b =
      c * (PowerSeries.coeff (i + 1) T - PowerSeries.coeff i (z * (b' * b'))) := by
    intro i
    have e : T = z * (PowerSeries.C (2 * ev b) * b' + z * (b' * b')) +
        PowerSeries.C (ev b * ev b) := by
      rw [← hb]; conv_lhs => rw [hbd]
      rw [map_mul, map_mul, map_ofNat]
      ring
    rw [e, map_add, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero i), hb']
    linear_combination (-(PowerSeries.coeff (i + 1) b)) * hcb
  intro N
  induction N with
  | zero =>
    intro _ i hi
    obtain rfl : i = 0 := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hb0
  | succ N ih =>
    intro hT i hi
    have hbN : HTo H N b := ih (hT.mono (Nat.le_succ N))
    by_cases hiN : i ≤ N
    · exact hbN i hiN
    · obtain rfl : i = N + 1 := by omega
      rw [key]
      refine H.mul_mem hc (H.sub_mem (hT _ le_rfl) (coeff_X_mul_mem N _ fun k hk => ?_))
      have hb'k : HTo H k b' := fun l hl => by rw [hb']; exact hbN _ (by omega)
      exact (hb'k.mul hb'k) k le_rfl

end HTo

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
theorem third_mul {R : Type*} [CommRing R] [Algebra C R] (D : Derivation C R R) {a b a2 b2 : R}
    (ha : D (D a) = a2) (hb : D (D b) = b2) :
    D (D (D (a * b))) = D a2 * b + 3 * a2 * D b + 3 * D a * b2 + a * D b2 := by
  subst ha hb
  simp only [D.leibniz, map_add, smul_eq_mul]
  ring

omit [CharZero C] in
theorem aeval_mem_subring {H : Subring F} (hc : ∀ c : C, algebraMap C F c ∈ H) {ξ : F}
    (hξ : ξ ∈ H) (p : C[X]) : aeval ξ p ∈ H := by
  rw [aeval_eq_sum_range]
  refine H.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact H.mul_mem (hc _) (H.pow_mem hξ i)

namespace AdjCore

variable {P : FlowCoeff C F} {s n j : ℕ} (K : AdjCore P s n j)

omit [CharZero C] in
theorem ev_facts :
    ev K.σ0 ^ 2 * (ev K.u1 * ev K.vt1) = 1 ∧ ev K.σ1 ^ 2 * (ev K.ut2 * ev K.v2) = 1 ∧
    ev (K.xx 0) ^ 2 * (-(ev K.u1 * ev K.v2)) = 1 ∧ ev (K.xx 1) ^ 2 * (ev K.u3 * ev K.v3) = 1 ∧
    ev (K.xx 2) ^ 2 * ((ev K.u3 - ev K.u1) * ev K.v3) = 1 ∧
    ev (K.xx 3) ^ 2 * (ev K.u3 * (ev K.v3 - ev K.v2)) = 1 ∧
    ev K.σ0 + ev K.σ1 = 0 ∧
    3 * ev K.u3 * ev K.v3 - ev K.u1 * ev K.v3 - ev K.v2 * ev K.u3 - ev K.u1 * ev K.v2 = 0 := by
  have hs := K.hs
  have hn := K.hn
  have hr : 2 * s + 2 * n ≠ 0 := by omega
  have h1 := congrArg ev K.hσ0
  have h2 := congrArg ev K.hσ1
  have h3 := congrArg ev K.hx0
  have h4 := congrArg ev K.hx1
  have h5 := congrArg ev K.hx2
  have h6 := congrArg ev K.hx3
  have h7 := congrArg ev K.hpot
  have h8 := congrArg ev K.hin
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    zero_pow hr, zero_pow (by omega : s + n ≠ 0), zero_pow hs.ne',
    zero_pow (by omega : 2 * n ≠ 0), zero_mul, mul_zero, sub_zero, zero_sub, add_zero,
    zero_add] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, by linear_combination h3, h4, h5, h6, h7, by linear_combination h8⟩

omit [CharZero C] in
theorem newton_v1 : ∃ A : PowerSeries F, psD P.d (psD P.d K.vt1) = z ^ j * A ∧
    ev A = -(ev K.σ1 ^ 3 * ev K.v2) := by
  have hs := K.hs
  obtain ⟨E, hE⟩ := K.hNv1
  refine ⟨_, hE, ?_⟩
  simp only [map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat,
    PowerSeries.constantCoeff_X, zero_pow (by omega : 2 * s + 2 * n ≠ 0),
    zero_pow (by omega : 3 * s + 3 * n ≠ 0), zero_mul, mul_zero, zero_sub, add_zero]

omit [CharZero C] in
theorem newton_u2 : ∃ A : PowerSeries F, psD P.d (psD P.d K.ut2) = z ^ j * A ∧
    ev A = -(ev K.σ0 ^ 3 * ev K.u1) := by
  have hs := K.hs
  obtain ⟨E, hE⟩ := K.hNu2
  refine ⟨_, hE, ?_⟩
  simp only [map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat,
    PowerSeries.constantCoeff_X, zero_pow (by omega : 2 * s + 2 * n ≠ 0),
    zero_pow (by omega : 3 * s + 3 * n ≠ 0), zero_mul, mul_zero, zero_sub, add_zero]

omit [CharZero C] in
theorem dd_zero {f G : PowerSeries F} {a : ℕ} (ha : a ≠ 0)
    (h : psD P.d (psD P.d f) = z ^ a * G) : P.d (P.d (ev f)) = 0 := by
  have h' := congrArg ev h
  simpa [constantCoeff_psD, zero_pow ha] using h'

omit [CharZero C] in
/-- **Third-derivative comparison** (potential against Newton). -/
theorem third : ∃ Y G A V : PowerSeries F,
    z ^ s * psD P.d (psD P.d (psD P.d G)) = z ^ j * Y ∧
    ev G = algebraMap C F K.U * ((ev K.σ0 * (ev K.u1 * ev K.vt1)) *
      (ev K.σ1 * (ev K.ut2 * ev K.v2)) *
      (ev K.σ0 * (ev K.u1 * ev K.vt1) - ev K.σ1 * (ev K.ut2 * ev K.v2))) ∧
    ev A = -(ev K.σ1 ^ 3 * ev K.v2) ∧ ev V = -(ev K.σ0 ^ 3 * ev K.u1) ∧
    ev Y = 3 * P.d (ev K.u1) * ev A + ev K.u1 * P.d (ev A) -
      (P.d (ev V) * ev K.v2 + 3 * ev V * P.d (ev K.v2)) := by
  have hs := K.hs
  have hn := K.hn
  have hr : 2 * s + 2 * n ≠ 0 := by omega
  obtain ⟨A, hA, hA0⟩ := K.newton_v1
  obtain ⟨V, hV, hV0⟩ := K.newton_u2
  obtain ⟨E1, hE1⟩ := K.hNu1
  obtain ⟨E2, hE2⟩ := K.hNv2
  obtain ⟨A1, hA1⟩ : ∃ A1 : PowerSeries F,
      psD P.d (psD P.d K.u1) = z ^ j * (z ^ (2 * s + 2 * n) * A1) :=
    ⟨_, by rw [hE1, pow_add, mul_assoc]⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : PowerSeries F,
      psD P.d (psD P.d K.v2) = z ^ j * (z ^ (2 * s + 2 * n) * B2) :=
    ⟨_, by rw [hE2, pow_add, mul_assoc]⟩
  have t1 := third_mul (psD P.d) hA1 hA
  have t2 := third_mul (psD P.d) hV hB2
  simp only [psD_X_pow_mul] at t1 t2
  obtain ⟨G, hGd⟩ : ∃ G : PowerSeries F, G =
      (PowerSeries.C (algebraMap C F K.U) - z ^ n * (K.xx 0 + K.xx 1 + K.xx 2 + K.xx 3)) *
        (K.σ0 * (K.u1 * K.vt1)) * (K.σ1 * (K.ut2 * K.v2)) *
        (K.σ0 * (K.u1 * K.vt1) - K.σ1 * (K.ut2 * K.v2)) := ⟨_, rfl⟩
  have hG : K.u1 * K.vt1 - K.ut2 * K.v2 = z ^ s * G := by
    rw [hGd]
    linear_combination (-(K.u1 * K.vt1 - K.ut2 * K.v2) * (K.σ1 ^ 2 * (K.ut2 * K.v2))) * K.hσ0 -
      (K.u1 * K.vt1 - K.ut2 * K.v2) * K.hσ1 +
      ((K.σ0 * (K.u1 * K.vt1)) * (K.σ1 * (K.ut2 * K.v2)) *
        (K.σ0 * (K.u1 * K.vt1) - K.σ1 * (K.ut2 * K.v2))) * K.hpot +
      K.σ0 * K.σ1 * (K.u1 * K.vt1) * (K.ut2 * K.v2) * K.hσ1 -
      K.σ0 * K.σ1 * (K.u1 * K.vt1) * (K.ut2 * K.v2) * K.hσ0
  have hG3 := congrArg (fun w => psD P.d (psD P.d (psD P.d w))) hG
  simp only [psD_X_pow_mul, map_sub] at hG3
  refine ⟨z ^ (2 * s + 2 * n) * (psD P.d A1 * K.vt1 + 3 * A1 * psD P.d K.vt1) +
      3 * psD P.d K.u1 * A + K.u1 * psD P.d A -
      (psD P.d V * K.v2 + 3 * V * psD P.d K.v2 +
        z ^ (2 * s + 2 * n) * (3 * psD P.d K.ut2 * B2 + K.ut2 * psD P.d B2)),
    G, A, V, ?_, ?_, hA0, hV0, ?_⟩
  · rw [← hG3, t1, t2]; ring
  · rw [hGd]
    simp only [map_mul, map_pow, map_sub, map_add, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, zero_pow hn.ne', zero_mul, sub_zero]
    ring
  · simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, PowerSeries.constantCoeff_X,
      constantCoeff_psD, zero_pow hr, zero_mul, zero_add, add_zero]

omit [CharZero C] in
/-- **Coefficient continuation** (TeX 4.2 at the order `s + n`): in a `d`-stable subring closed
under primitives and containing `ev σ0` and its inverse, the leading exterior potential. -/
theorem ext_mem (hj : 0 < j) (H : Subring F) (hint : ∀ f : F, P.d f ∈ H → f ∈ H)
    (hβ : ev K.σ0 ∈ H) (hβi : (ev K.σ0)⁻¹ ∈ H) (h2 : (2 : F)⁻¹ ∈ H) (h2' : (2 : F) ≠ 0) :
    ev (K.xx 0 + K.xx 1 + K.xx 2 + K.xx 3) ∈ H := by
  have hs := K.hs
  have hn := K.hn
  obtain ⟨e0, e1, -, -, -, -, hσ, -⟩ := K.ev_facts
  have ha0 : ev K.σ0 ≠ 0 := by
    intro h; rw [h] at e0; simp at e0
  have hs1 : ev K.σ1 = -ev K.σ0 := by linear_combination hσ
  have hs1H : ev K.σ1 ∈ H := by rw [hs1]; exact H.neg_mem hβ
  have hu1 : HTo H (s + n) K.u1 := by
    intro i hi
    obtain ⟨E, hE⟩ := K.hNu1
    have h := congrArg (PowerSeries.coeff i) hE
    rw [coeff_psD, coeff_psD, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at h
    exact hint _ (hint _ (h ▸ H.zero_mem))
  have hv2 : HTo H (s + n) K.v2 := by
    intro i hi
    obtain ⟨E, hE⟩ := K.hNv2
    have h := congrArg (PowerSeries.coeff i) hE
    rw [coeff_psD, coeff_psD, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at h
    exact hint _ (hint _ (h ▸ H.zero_mem))
  have sig : ∀ N, N ≤ s + n → HTo H N K.vt1 → HTo H N K.ut2 →
      HTo H N K.σ0 ∧ HTo H N K.σ1 := by
    intro N hN hvt hut
    constructor
    · have hT : HTo H N (K.σ0 ^ 2) :=
        HTo.div (f := K.u1 * K.vt1) (g := K.σ0 ^ 2) (h := 1) (by linear_combination K.hσ0)
          (H.pow_mem hβ 2) (by rw [map_mul]; exact e0) N ((hu1.mono hN).mul hvt) hto_one
      exact HTo.sqrt (b := K.σ0) (T := K.σ0 ^ 2) (by ring) (H.mul_mem hβi h2)
        (by field_simp) hβ N hT
    · have hT : HTo H N (K.σ1 ^ 2) :=
        HTo.div (f := K.ut2 * K.v2) (g := K.σ1 ^ 2) (h := 1) (by linear_combination K.hσ1)
          (H.pow_mem hs1H 2) (by rw [map_mul]; exact e1) N (hut.mul (hv2.mono hN)) hto_one
      exact HTo.sqrt (b := K.σ1) (T := K.σ1 ^ 2) (by ring) (H.neg_mem (H.mul_mem hβi h2))
        (by rw [hs1]; field_simp) hs1H N hT
  have main : ∀ M, M ≤ s + n →
      PowerSeries.coeff M K.vt1 ∈ H ∧ PowerSeries.coeff M K.ut2 ∈ H := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro hM
      have hlow : ∀ k, k + j ≤ M → HTo H k K.vt1 ∧ HTo H k K.ut2 := fun k hk =>
        ⟨fun i hi => (ih i (by omega) (by omega)).1, fun i hi => (ih i (by omega) (by omega)).2⟩
      constructor
      · obtain ⟨E, hE⟩ := K.hNv1
        have h := congrArg (PowerSeries.coeff M) hE
        rw [coeff_psD, coeff_psD] at h
        refine hint _ (hint _ ?_)
        rw [h]
        refine hto_X_pow_mul (N := M) j _ (fun k hk => ?_) M le_rfl
        obtain ⟨hvt, hut⟩ := hlow k hk
        obtain ⟨h0, h1⟩ := sig k (by omega) hvt hut
        exact ((((hto_two.neg.mul (h0.pow 3)).mul
          (hto_X_pow_mul _ _ fun i hi => hvt i (by omega))).sub
          ((h1.pow 3).mul (hv2.mono (by omega)))).add
          (hto_X_pow_mul _ _ fun i hi => by omega)) k le_rfl
      · obtain ⟨E, hE⟩ := K.hNu2
        have h := congrArg (PowerSeries.coeff M) hE
        rw [coeff_psD, coeff_psD] at h
        refine hint _ (hint _ ?_)
        rw [h]
        refine hto_X_pow_mul (N := M) j _ (fun k hk => ?_) M le_rfl
        obtain ⟨hvt, hut⟩ := hlow k hk
        obtain ⟨h0, h1⟩ := sig k (by omega) hvt hut
        exact ((((hto_two.neg.mul (h1.pow 3)).mul
          (hto_X_pow_mul _ _ fun i hi => hut i (by omega))).sub
          ((h0.pow 3).mul (hu1.mono (by omega)))).add
          (hto_X_pow_mul _ _ fun i hi => by omega)) k le_rfl
  obtain ⟨h0, h1⟩ := sig (s + n) le_rfl (fun i hi => (main i hi).1) (fun i hi => (main i hi).2)
  have h := congrArg (PowerSeries.coeff (s + n)) K.hpot
  rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right s n), Nat.add_sub_cancel_left,
    PowerSeries.coeff_C, ite_eq_right hn.ne', PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have e : ev (K.xx 0 + K.xx 1 + K.xx 2 + K.xx 3) =
      -(PowerSeries.coeff (s + n) K.σ0 + PowerSeries.coeff (s + n) K.σ1) := by
    linear_combination h
  rw [e]
  exact H.neg_mem (H.add_mem (h0 _ le_rfl) (h1 _ le_rfl))

/-- **The order-`s+n` comparison `hY`** of `four_pole_adj_large`, at a good point. -/
theorem hY_of [IsAlgClosed C] (hj : 0 < j) {β : F} (hβd : β = (ev K.σ0)⁻¹) {ρ : Fin 4 → F}
    (hρd : ρ = fun i => (ev (K.xx i))⁻¹) :
    ∀ (BP : C[X]) (x₀ : C), β ^ 2 = aeval P.ξ BP → BP.eval x₀ ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1 := by
  intro BP x₀ hB hx₀
  obtain ⟨pt, H, hc, hξ, hle, hd, hinv, hint, hsq⟩ := P.exists_goodPoint x₀
  have hB2 : β ^ 2 ∈ H := by rw [hB]; exact aeval_mem_subring hc hξ BP
  have hv : ¬ pt.v (β ^ 2) < 1 := by rw [hB, pt.v_aeval_eq_one hx₀]; exact lt_irrefl _
  have hβH : β ∈ H := hsq β hB2 hv
  have hβi : β⁻¹ ∈ H := by
    have e : β⁻¹ = β * (β ^ 2)⁻¹ := by
      rcases eq_or_ne β 0 with rfl | h
      · simp
      · field_simp
    rw [e]; exact H.mul_mem hβH (hinv _ hB2 hv)
  have h2 : (2 : F)⁻¹ ∈ H := by
    rw [← map_ofNat (algebraMap C F) 2, ← map_inv₀]; exact hc _
  have hs0 : ev K.σ0 = β⁻¹ := by rw [hβd, inv_inv]
  have hΞ := K.ext_mem hj H hint (by rw [hs0]; exact hβi) (by rw [← hβd]; exact hβH) h2
    (ofNat_ne_zero_F (C := C) 2)
  refine ⟨pt, hle _ ?_⟩
  have e : ∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹))) =
      P.d (P.d (P.d (β ^ 3 * ev (K.xx 0 + K.xx 1 + K.xx 2 + K.xx 3)))) := by
    rw [Fin.sum_univ_four, hρd]
    simp only [inv_inv, map_add, mul_add]
  rw [e]
  exact hd _ (hd _ (hd _ (H.mul_mem (H.pow_mem hβH 3) hΞ)))

/-- **TeX Section 4.8 on the divided series core**: a varying ratio of leading pole squares is
impossible. -/
theorem «false» [IsAlgClosed C] (hU : K.U ≠ 0)
    (hvar : ∃ i i' : Fin 4, P.d (adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i /
      adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i') ≠ 0) : False := by
  have hs := K.hs
  have hn := K.hn
  have hr : 2 * s + 2 * n ≠ 0 := by omega
  have h2F : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  obtain ⟨e0, e1, ex0, ex1, ex2, ex3, hσ, hin⟩ := K.ev_facts
  have ha0 : ev K.σ0 ≠ 0 := by
    intro h; rw [h] at e0; simp at e0
  have hh0 : ev K.u1 ≠ 0 := by
    intro h; rw [h] at e0; simp at e0
  have hk0 : ev K.v2 ≠ 0 := by
    intro h; rw [h] at e1; simp at e1
  obtain ⟨β, hβd⟩ : ∃ β : F, β = (ev K.σ0)⁻¹ := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := by rw [hβd]; exact inv_ne_zero ha0
  have hs0 : ev K.σ0 = β⁻¹ := by rw [hβd, inv_inv]
  have hs1 : ev K.σ1 = -β⁻¹ := by rw [← hs0]; linear_combination hσ
  rw [hs0] at e0
  rw [hs1] at e1
  have hvt : ev K.vt1 = β ^ 2 / ev K.u1 := by
    field_simp
    field_simp at e0
    linear_combination e0
  have hut : ev K.ut2 = β ^ 2 / ev K.v2 := by
    field_simp
    field_simp at e1
    linear_combination e1
  have hjr : j + (2 * s + 2 * n) ≠ 0 := by omega
  have hh : P.d (P.d (ev K.u1)) = 0 := by obtain ⟨E, hE⟩ := K.hNu1; exact dd_zero hjr hE
  have hk : P.d (P.d (ev K.v2)) = 0 := by obtain ⟨E, hE⟩ := K.hNv2; exact dd_zero hjr hE
  have hx : P.d (P.d (ev K.u3)) = 0 := by obtain ⟨E, hE⟩ := K.hNu3; exact dd_zero hjr hE
  have hy : P.d (P.d (ev K.v3)) = 0 := by obtain ⟨E, hE⟩ := K.hNv3; exact dd_zero hjr hE
  rcases Nat.eq_zero_or_pos j with hj0 | hj
  · -- critical order
    subst hj0
    obtain ⟨A, hA, hA0⟩ := K.newton_v1
    obtain ⟨V, hV, hV0⟩ := K.newton_u2
    have a1 := congrArg ev hA
    have a2 := congrArg ev hV
    rw [pow_zero, one_mul, constantCoeff_psD, constantCoeff_psD] at a1 a2
    rw [hA0, hs1, hvt] at a1
    rw [hV0, hs0, hut] at a2
    exact adjacent_critical_inf P.d hh0 hk0 hβ0 hh hk (by rw [a1]; ring) (by rw [a2]; ring)
  · have hp : P.d (P.d (β ^ 2 / ev K.u1)) = 0 := by
      obtain ⟨A, hA, -⟩ := K.newton_v1
      rw [← hvt]; exact dd_zero hj.ne' hA
    have hq : P.d (P.d (β ^ 2 / ev K.v2)) = 0 := by
      obtain ⟨A, hA, -⟩ := K.newton_u2
      rw [← hut]; exact dd_zero hj.ne' hA
    obtain ⟨Y, G, A, V, hYG, hG0, hA0, hV0, hY0⟩ := K.third
    have hAc : ev A = β⁻¹ ^ 3 * ev K.v2 := by rw [hA0, hs1]; ring
    have hVc : ev V = -(β⁻¹ ^ 3 * ev K.u1) := by rw [hV0, hs0]
    have hGc : ev G = -(β ^ 3 * algebraMap C F K.U + β ^ 3 * algebraMap C F K.U) := by
      rw [hG0, hs0, hs1, hvt, hut]
      field_simp
      ring
    rw [hAc, hVc] at hY0
    simp only [map_neg, P.d.leibniz, smul_eq_mul] at hY0
    have hE : 2 * (β ^ 2 * P.d (β⁻¹ ^ 3)) = -3 * (P.d (β ^ 2) * β⁻¹ ^ 3) := by
      simp only [P.d.leibniz_pow, P.d.leibniz_inv, smul_eq_mul, nsmul_eq_mul]
      push_cast
      field_simp
    have hb53 : β ^ 5 * β⁻¹ ^ 3 = β ^ 2 := by field_simp
    have hb33 : β ^ 3 * β⁻¹ ^ 3 = 1 := by field_simp
    have hbb : β ^ 2 * β⁻¹ ^ 2 = 1 := by field_simp
    have hG3 : ev (psD P.d (psD P.d (psD P.d G))) =
        -(P.d (P.d (P.d (β ^ 3 * algebraMap C F K.U))) +
          P.d (P.d (P.d (β ^ 3 * algebraMap C F K.U)))) := by
      rw [constantCoeff_psD, constantCoeff_psD, constantCoeff_psD, hGc]
      simp only [map_neg, map_add]
    have hzj : (z ^ j : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hzs : (z ^ s : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hl : P.d (ev K.u1 * ev K.v2) = ev K.u1 * P.d (ev K.v2) + ev K.v2 * P.d (ev K.u1) := by
      rw [P.d.leibniz]; rfl
    obtain ⟨ρ, hρd⟩ : ∃ ρ : Fin 4 → F, ρ = fun i => (ev (K.xx i))⁻¹ := ⟨_, rfl⟩
    have key : ∀ a b : F, a ^ 2 * b = 1 → (a⁻¹) ^ 2 = algebraMap C F 1 * b := by
      intro a b hab
      rw [map_one, one_mul, inv_pow]
      exact (eq_inv_of_mul_eq_one_right hab).symm
    have hρ : ∀ i, ρ i ^ 2 =
        algebraMap C F 1 * adjSq (ev K.u1) (ev K.v2) (ev K.u3) (ev K.v3) i := by
      intro i
      rw [hρd]
      fin_cases i
      · exact key _ _ ex0
      · exact key _ _ ex1
      · exact key _ _ ex2
      · exact key _ _ ex3
    have hρ0 : ∀ i, ρ i ≠ 0 := by
      intro i h0
      have h := hρ i
      rw [h0] at h
      have hx0 : ev (K.xx i) = 0 := by rw [hρd] at h0; simpa using h0
      fin_cases i
      · rw [show ev (K.xx 0) = 0 from hx0] at ex0; simp at ex0
      · rw [show ev (K.xx 1) = 0 from hx0] at ex1; simp at ex1
      · rw [show ev (K.xx 2) = 0 from hx0] at ex2; simp at ex2
      · rw [show ev (K.xx 3) = 0 from hx0] at ex3; simp at ex3
    rcases lt_trichotomy j s with hlt | heq | hgt
    · -- `j < s`
      have e : Y = z ^ (s - j) * psD P.d (psD P.d (psD P.d G)) := by
        apply mul_left_cancel₀ hzj
        rw [← hYG, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      have e' := congrArg ev e
      rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul, hY0] at e'
      refine four_pole_adj_small P.d hh0 hk0 hβ0 hh hp hk hx hy hin ?_ hvar
      rw [hl]
      linear_combination β ^ 5 * e' -
        4 * (ev K.u1 * P.d (ev K.v2) + ev K.v2 * P.d (ev K.u1)) * hb53 -
        ev K.u1 * ev K.v2 * β ^ 3 * hE + 3 * ev K.u1 * ev K.v2 * P.d (β ^ 2) * hb33
    · -- `j ≥ s`
      have hlam : ∃ lam : C, -2 * P.d (P.d (P.d (β ^ 3 * algebraMap C F K.U))) =
          algebraMap C F lam * (4 * P.d (ev K.u1 * ev K.v2) * β⁻¹ ^ 3 -
            3 * (ev K.u1 * ev K.v2) * β⁻¹ ^ 5 * P.d (β ^ 2)) := by
        subst heq
        have e : psD P.d (psD P.d (psD P.d G)) = Y := mul_left_cancel₀ hzj hYG
        have e' := congrArg ev e
        rw [hG3, hY0] at e'
        refine ⟨1, ?_⟩
        rw [map_one, one_mul, hl]
        linear_combination e' + ev K.u1 * ev K.v2 * β⁻¹ ^ 2 * hE -
          2 * ev K.u1 * ev K.v2 * P.d (β⁻¹ ^ 3) * hbb
      obtain ⟨lam, hthird⟩ := hlam
      refine four_pole_adj_large P hh0 hk0 hβ0 hh hp hk hq hx hy hin hvar 1 ρ hρ0 hρ K.U lam hU
        hthird ?_
      exact K.hY_of hj hβd hρd
    · have hlam : ∃ lam : C, -2 * P.d (P.d (P.d (β ^ 3 * algebraMap C F K.U))) =
          algebraMap C F lam * (4 * P.d (ev K.u1 * ev K.v2) * β⁻¹ ^ 3 -
            3 * (ev K.u1 * ev K.v2) * β⁻¹ ^ 5 * P.d (β ^ 2)) := by
        have e : psD P.d (psD P.d (psD P.d G)) = z ^ (j - s) * Y := by
          apply mul_left_cancel₀ hzs
          rw [hYG, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
        have e' := congrArg ev e
        rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul, hG3]
          at e'
        refine ⟨0, ?_⟩
        rw [map_zero, zero_mul]
        linear_combination e'
      obtain ⟨lam, hthird⟩ := hlam
      refine four_pole_adj_large P hh0 hk0 hβ0 hh hp hk hq hx hy hin hvar 1 ρ hρ0 hρ K.U lam hU
        hthird ?_
      exact K.hY_of hj hβd hρd

end AdjCore

end Core

end DimTwoTangent
end Saari.EqualMass
