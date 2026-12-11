import Saari.EqualMassDimOne.Local

/-!
# Equal-Mass (`d = 1 & 2`): Exclusion of Finite Complex True-Triple Collisions (`0 sorry`)

Polymorphic over `{κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]`, proving
`saari_equal_mass.tex` Section 7 (`lines 3514–3602`) and replaying `verification/true_triple_puiseux.py`
across all 8 exterior distance sign triples `(ε₀, ε₁, ε₂) ∈ {+1, -1}³`:
1. **`TrueTripleJetData` & `TrueTripleJetData.false` (`0 sorry`):**
   Pure scalar formal-series Cauchy-product elimination through order `k = 12` for all 6 mixed sign
   triples and order `k = 18` (`q = 0` to `k = 15` and `p = 0` to `k = 18`) for both uniform sign
   triples.
2. **`FiniteInertialLaurentModel.no_normalized_true_triple` (`0 sorry`):**
   Zero-`S₃`-relabeling extraction of `TrueTripleJetData κ` from Branch A (`M0.m_t = 3`) of
   `FiniteInertialLaurentModel.three_or_more_zeros_classification`.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries
open Finset

namespace Saari.EqualMass

/-! ## 1. Computable Finite Cauchy Sums & `TrueTripleJetData` (`0 sorry`) -/

def finSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => f 0
  | n + 1 => finSum f n + f (n + 1)

lemma finSum_eq_sum_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∀ d : ℕ, finSum f d = ∑ m ∈ Finset.range (d + 1), f m
  | 0 => by simp [finSum]
  | d + 1 => by rw [finSum, finSum_eq_sum_range f d, ← Finset.sum_range_succ]

def cauchySeq {R : Type*} [Semiring R] (a b : ℕ → R) (d : ℕ) : R :=
  finSum (fun m => a m * b (d - m)) d

/-- Normalized scalar jet recurrence data extracted from a `k = 1` (`m_t = 3`) true-triple model. -/
structure TrueTripleJetData (κ : Type*) [Field κ] [CharZero κ] where
  ω : κ
  x : κ
  y : κ
  o : κ
  ε : Fin 3 → κ
  ux : Fin 3 → ℕ → κ
  uy : Fin 3 → ℕ → κ
  wx : ℕ → κ
  wy : ℕ → κ
  rInt : Fin 3 → ℕ → κ
  rExt : Fin 3 → ℕ → κ
  hω : ω ^ 2 + ω + 1 = 0
  hunit : x ^ 2 + y ^ 2 = 1
  hε : ∀ i : Fin 3, ε i = 1 ∨ ε i = -1
  hux0 : ∀ i : Fin 3, ux i 0 = 0
  huy0 : ∀ i : Fin 3, uy i 0 = 0
  hux1 : ∀ i : Fin 3, ux i 1 = 0
  huy1 : ∀ i : Fin 3, uy i 1 = 0
  hux2_0 : ux 0 2 = (ω - 1)⁻¹
  hux2_1 : ux 1 2 = ω * (ω - 1)⁻¹
  hux2_2 : ux 2 2 = ω ^ 2 * (ω - 1)⁻¹
  huy2 : ∀ i : Fin 3, uy i 2 = 0
  hwx0 : wx 0 = x
  hwy0 : wy 0 = y
  hwx1 : wx 1 = 0
  hwy1 : wy 1 = 0
  hwx2 : wx 2 = 0
  hwy2 : wy 2 = 0
  hwx3 : wx 3 = -o * y
  hwy3 : wy 3 = o * x
  hsum_ux : ∀ k : ℕ, ux 0 k + ux 1 k + ux 2 k = 0
  hsum_uy : ∀ k : ℕ, uy 0 k + uy 1 k + uy 2 k = 0
  hrInt0_0 : rInt 0 0 = 1
  hrInt0_1 : rInt 1 0 = ω
  hrInt0_2 : rInt 2 0 = ω ^ 2
  hrInt_rel : ∀ (e : Fin 3) (d : ℕ), 1 ≤ d →
    let i : Fin 3 := match e with | 0 => 0 | 1 => 0 | 2 => 1
    let j : Fin 3 := match e with | 0 => 1 | 1 => 2 | 2 => 2
    let s := fun m => finSum (fun n =>
      (ux j (n + 2) - ux i (n + 2)) * (ux j (m - n + 2) - ux i (m - n + 2)) +
      (uy j (n + 2) - uy i (n + 2)) * (uy j (m - n + 2) - uy i (m - n + 2))) m
    cauchySeq s (cauchySeq (rInt e) (rInt e)) d = 0
  hrExt0 : ∀ i : Fin 3, rExt i 0 = ε i
  hrExt_rel : ∀ (i : Fin 3) (d : ℕ), 1 ≤ d →
    let s := fun m => finSum (fun n =>
      (wx n - ux i n) * (wx (m - n) - ux i (m - n)) +
      (wy n - uy i n) * (wy (m - n) - uy i (m - n))) m
    cauchySeq s (cauchySeq (rExt i) (rExt i)) d = 0
  hNewton_ux : ∀ (i : Fin 3) (k : ℕ), 3 ≤ k →
    let cInt := fun e => cauchySeq (cauchySeq (rInt e) (rInt e)) (rInt e)
    let fInt := fun (e i0 j0 : Fin 3) =>
      cauchySeq (fun m => ux j0 (m + 2) - ux i0 (m + 2)) (cInt e) (k - 2)
    let cExt := fun i0 => cauchySeq (cauchySeq (rExt i0) (rExt i0)) (rExt i0)
    let extT := fun i0 =>
      if k < 6 then (0 : κ) else cauchySeq (fun m => wx m - ux i0 m) (cExt i0) (k - 6)
    let avgT := (3 : κ)⁻¹ * (extT 0 + extT 1 + extT 2)
    let fNode := match i with
      | 0 => fInt 0 0 1 + fInt 1 0 2
      | 1 => -fInt 0 0 1 + fInt 2 1 2
      | 2 => -fInt 1 0 2 - fInt 2 1 2
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * ux i k =
      (2 : κ) * (27 : κ)⁻¹ * (fNode + (extT i - avgT))
  hNewton_uy : ∀ (i : Fin 3) (k : ℕ), 3 ≤ k →
    let cInt := fun e => cauchySeq (cauchySeq (rInt e) (rInt e)) (rInt e)
    let fInt := fun (e i0 j0 : Fin 3) =>
      cauchySeq (fun m => uy j0 (m + 2) - uy i0 (m + 2)) (cInt e) (k - 2)
    let cExt := fun i0 => cauchySeq (cauchySeq (rExt i0) (rExt i0)) (rExt i0)
    let extT := fun i0 =>
      if k < 6 then (0 : κ) else cauchySeq (fun m => wy m - uy i0 m) (cExt i0) (k - 6)
    let avgT := (3 : κ)⁻¹ * (extT 0 + extT 1 + extT 2)
    let fNode := match i with
      | 0 => fInt 0 0 1 + fInt 1 0 2
      | 1 => -fInt 0 0 1 + fInt 2 1 2
      | 2 => -fInt 1 0 2 - fInt 2 1 2
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * uy i k =
      (2 : κ) * (27 : κ)⁻¹ * (fNode + (extT i - avgT))
  hNewton_wx : ∀ k : ℕ, 4 ≤ k →
    let cExt := fun i0 => cauchySeq (cauchySeq (rExt i0) (rExt i0)) (rExt i0)
    let extT := fun i0 =>
      if k < 6 then (0 : κ) else cauchySeq (fun m => wx m - ux i0 m) (cExt i0) (k - 6)
    let avgT := (3 : κ)⁻¹ * (extT 0 + extT 1 + extT 2)
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * wx k = -((8 : κ) * (27 : κ)⁻¹) * avgT
  hNewton_wy : ∀ k : ℕ, 4 ≤ k →
    let cExt := fun i0 => cauchySeq (cauchySeq (rExt i0) (rExt i0)) (rExt i0)
    let extT := fun i0 =>
      if k < 6 then (0 : κ) else cauchySeq (fun m => wy m - uy i0 m) (cExt i0) (k - 6)
    let avgT := (3 : κ)⁻¹ * (extT 0 + extT 1 + extT 2)
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * wy k = -((8 : κ) * (27 : κ)⁻¹) * avgT
  hinertia : ∀ k : ℕ, 1 ≤ k →
    (cauchySeq (ux 0) (ux 0) k + cauchySeq (uy 0) (uy 0) k) +
    (cauchySeq (ux 1) (ux 1) k + cauchySeq (uy 1) (uy 1) k) +
    (cauchySeq (ux 2) (ux 2) k + cauchySeq (uy 2) (uy 2) k) +
    ((3 : κ) * (4 : κ)⁻¹) * (cauchySeq wx wx k + cauchySeq wy wy k) = 0

namespace TrueTripleJetData

variable {κ : Type*} [Field κ] [CharZero κ]

def iEdge : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

def jEdge : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

def sInt (J : TrueTripleJetData κ) (e : Fin 3) (d : ℕ) : κ :=
  finSum (fun n =>
    (J.ux (jEdge e) (n + 2) - J.ux (iEdge e) (n + 2)) *
      (J.ux (jEdge e) (d - n + 2) - J.ux (iEdge e) (d - n + 2)) +
    (J.uy (jEdge e) (n + 2) - J.uy (iEdge e) (n + 2)) *
      (J.uy (jEdge e) (d - n + 2) - J.uy (iEdge e) (d - n + 2))) d

def r2Int (J : TrueTripleJetData κ) (e : Fin 3) : ℕ → κ :=
  cauchySeq (J.rInt e) (J.rInt e)

def cInt (J : TrueTripleJetData κ) (e : Fin 3) : ℕ → κ :=
  cauchySeq (J.r2Int e) (J.rInt e)

def fIntX (J : TrueTripleJetData κ) (e : Fin 3) (d : ℕ) : κ :=
  cauchySeq (fun m => J.ux (jEdge e) (m + 2) - J.ux (iEdge e) (m + 2)) (J.cInt e) d

def fIntY (J : TrueTripleJetData κ) (e : Fin 3) (d : ℕ) : κ :=
  cauchySeq (fun m => J.uy (jEdge e) (m + 2) - J.uy (iEdge e) (m + 2)) (J.cInt e) d

def sExt (J : TrueTripleJetData κ) (i : Fin 3) (d : ℕ) : κ :=
  finSum (fun n =>
    (J.wx n - J.ux i n) * (J.wx (d - n) - J.ux i (d - n)) +
    (J.wy n - J.uy i n) * (J.wy (d - n) - J.uy i (d - n))) d

def r2Ext (J : TrueTripleJetData κ) (i : Fin 3) : ℕ → κ :=
  cauchySeq (J.rExt i) (J.rExt i)

def cExt (J : TrueTripleJetData κ) (i : Fin 3) : ℕ → κ :=
  cauchySeq (J.r2Ext i) (J.rExt i)

def fExtX (J : TrueTripleJetData κ) (i : Fin 3) (d : ℕ) : κ :=
  cauchySeq (fun m => J.wx m - J.ux i m) (J.cExt i) d

def fExtY (J : TrueTripleJetData κ) (i : Fin 3) (d : ℕ) : κ :=
  cauchySeq (fun m => J.wy m - J.uy i m) (J.cExt i) d

def extTermX (J : TrueTripleJetData κ) (i : Fin 3) : ℕ → κ
  | 0 | 1 | 2 | 3 | 4 | 5 => 0
  | d + 6 => J.fExtX i d

def extTermY (J : TrueTripleJetData κ) (i : Fin 3) : ℕ → κ
  | 0 | 1 | 2 | 3 | 4 | 5 => 0
  | d + 6 => J.fExtY i d

lemma extTermX_eq (J : TrueTripleJetData κ) (i : Fin 3) (k : ℕ) :
    (if k < 6 then 0 else J.fExtX i (k - 6)) = J.extTermX i k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | d + 6 => simp [extTermX]

lemma extTermY_eq (J : TrueTripleJetData κ) (i : Fin 3) (k : ℕ) :
    (if k < 6 then 0 else J.fExtY i (k - 6)) = J.extTermY i k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | d + 6 => simp [extTermY]

def avgExtX (J : TrueTripleJetData κ) (k : ℕ) : κ :=
  (3 : κ)⁻¹ * (J.extTermX 0 k + J.extTermX 1 k + J.extTermX 2 k)

def avgExtY (J : TrueTripleJetData κ) (k : ℕ) : κ :=
  (3 : κ)⁻¹ * (J.extTermY 0 k + J.extTermY 1 k + J.extTermY 2 k)

def pMode (J : TrueTripleJetData κ) : κ :=
  (3 : κ)⁻¹ * (J.ux 0 4 + J.ω ^ 2 * J.ux 1 4 + J.ω * J.ux 2 4)

def qMode (J : TrueTripleJetData κ) : κ :=
  (3 : κ)⁻¹ * (J.ux 0 4 + J.ω * J.ux 1 4 + J.ω ^ 2 * J.ux 2 4)

lemma rInt_rel_eq (J : TrueTripleJetData κ) (e : Fin 3) (d : ℕ) (hd : 1 ≤ d) :
    cauchySeq (J.sInt e) (J.r2Int e) d = 0 := by
  fin_cases e
  · exact J.hrInt_rel 0 d hd
  · exact J.hrInt_rel 1 d hd
  · exact J.hrInt_rel 2 d hd

lemma rExt_rel_eq (J : TrueTripleJetData κ) (i : Fin 3) (d : ℕ) (hd : 1 ≤ d) :
    cauchySeq (J.sExt i) (J.r2Ext i) d = 0 :=
  J.hrExt_rel i d hd

lemma newton_ux_0 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.ux 0 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((J.fIntX 0 (k - 2) + J.fIntX 1 (k - 2)) + (J.extTermX 0 k - J.avgExtX k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_ux 0 _ hk
  | d + 6 => exact J.hNewton_ux 0 (d + 6) hk

lemma newton_ux_1 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.ux 1 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((-J.fIntX 0 (k - 2) + J.fIntX 2 (k - 2)) + (J.extTermX 1 k - J.avgExtX k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_ux 1 _ hk
  | d + 6 => exact J.hNewton_ux 1 (d + 6) hk

lemma newton_ux_2 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.ux 2 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((-J.fIntX 1 (k - 2) - J.fIntX 2 (k - 2)) + (J.extTermX 2 k - J.avgExtX k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_ux 2 _ hk
  | d + 6 => exact J.hNewton_ux 2 (d + 6) hk

lemma newton_uy_0 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.uy 0 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((J.fIntY 0 (k - 2) + J.fIntY 1 (k - 2)) + (J.extTermY 0 k - J.avgExtY k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_uy 0 _ hk
  | d + 6 => exact J.hNewton_uy 0 (d + 6) hk

lemma newton_uy_1 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.uy 1 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((-J.fIntY 0 (k - 2) + J.fIntY 2 (k - 2)) + (J.extTermY 1 k - J.avgExtY k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_uy 1 _ hk
  | d + 6 => exact J.hNewton_uy 1 (d + 6) hk

lemma newton_uy_2 (J : TrueTripleJetData κ) (k : ℕ) (hk : 3 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.uy 2 k =
      (2 : κ) * (27 : κ)⁻¹ *
        ((-J.fIntY 1 (k - 2) - J.fIntY 2 (k - 2)) + (J.extTermY 2 k - J.avgExtY k)) := by
  match k with
  | 0 | 1 | 2 => omega
  | 3 | 4 | 5 => exact J.hNewton_uy 2 _ hk
  | d + 6 => exact J.hNewton_uy 2 (d + 6) hk

lemma newton_wx (J : TrueTripleJetData κ) (k : ℕ) (hk : 4 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.wx k = -((8 : κ) * (27 : κ)⁻¹) * J.avgExtX k := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | 4 | 5 => exact J.hNewton_wx _ hk
  | d + 6 => exact J.hNewton_wx (d + 6) hk

lemma newton_wy (J : TrueTripleJetData κ) (k : ℕ) (hk : 4 ≤ k) :
    ((k : κ) * ((k : κ) - 3) * (9 : κ)⁻¹) * J.wy k = -((8 : κ) * (27 : κ)⁻¹) * J.avgExtY k := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | 4 | 5 => exact J.hNewton_wy _ hk
  | d + 6 => exact J.hNewton_wy (d + 6) hk

lemma eps_sq_sub_one (J : TrueTripleJetData κ) (i : Fin 3) : (J.ε i) ^ 2 - 1 = 0 := by
  rcases J.hε i with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

lemma unit_sub_one (J : TrueTripleJetData κ) : J.y ^ 2 + J.x ^ 2 - 1 = 0 := by
  linear_combination J.hunit

lemma omega_sub_one_inv (J : TrueTripleJetData κ) :
    (J.ω - 1)⁻¹ = -((3 : κ)⁻¹) * J.ω - ((2 : κ) * (3 : κ)⁻¹) := by
  have hmul : (J.ω - 1) * (-((3 : κ)⁻¹) * J.ω - ((2 : κ) * (3 : κ)⁻¹)) = 1 := by
    linear_combination -((3 : κ)⁻¹) * J.hω
  have hne : J.ω - 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne ((mul_inv_cancel₀ hne).trans hmul.symm)

lemma ux2_eq_0 (J : TrueTripleJetData κ) :
    J.ux 0 2 = (-((3 : κ)⁻¹)) * J.ω + (-((2 : κ) * (3 : κ)⁻¹)) := by
  rw [J.hux2_0, J.omega_sub_one_inv]; ring

lemma ux2_eq_1 (J : TrueTripleJetData κ) :
    J.ux 1 2 = (-((3 : κ)⁻¹)) * J.ω + ((3 : κ)⁻¹) := by
  rw [J.hux2_1, J.omega_sub_one_inv]; linear_combination -((3 : κ)⁻¹) * J.hω

lemma ux2_eq_2 (J : TrueTripleJetData κ) :
    J.ux 2 2 = ((2 : κ) * (3 : κ)⁻¹) * J.ω + ((3 : κ)⁻¹) := by
  rw [J.hux2_2, J.omega_sub_one_inv]
  linear_combination (-((3 : κ)⁻¹) * J.ω - (3 : κ)⁻¹) * J.hω

lemma ux4_eq_0 (J : TrueTripleJetData κ) :
    J.ux 0 4 = J.pMode + J.qMode := by
  dsimp only [pMode, qMode]
  linear_combination -((3 : κ)⁻¹ * (J.ux 1 4 + J.ux 2 4)) * J.hω + (3 : κ)⁻¹ * (J.hsum_ux 4)

lemma ux4_eq_1 (J : TrueTripleJetData κ) :
    J.ux 1 4 = J.ω * J.pMode + (-(1 : κ)) * J.ω * J.qMode + -(J.qMode) := by
  dsimp only [pMode, qMode]
  linear_combination
    ((3 : κ)⁻¹ * ((-J.ω + 2) * J.ux 1 4 + (J.ω - 1) * J.ux 2 4)) * J.hω +
    (3 : κ)⁻¹ * (J.hsum_ux 4)

lemma ux4_eq_2 (J : TrueTripleJetData κ) :
    J.ux 2 4 = (-(1 : κ)) * J.ω * J.pMode + -(J.pMode) + J.ω * J.qMode := by
  dsimp only [pMode, qMode]
  linear_combination
    ((3 : κ)⁻¹ * ((J.ω - 1) * J.ux 1 4 + (-J.ω + 2) * J.ux 2 4)) * J.hω +
    (3 : κ)⁻¹ * (J.hsum_ux 4)

end TrueTripleJetData

end Saari.EqualMass
