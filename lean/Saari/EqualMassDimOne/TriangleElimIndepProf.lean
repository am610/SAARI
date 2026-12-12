import Saari.EqualMassDimOne.TriangleElimIndepDet

/-!
# Equal-Mass, dimension one: the elimination pipeline with packed-integer certificates

For a profile whose minimal polynomial has large degree the adjugate route of `Prof.Ac` is too
expensive.  Here the stripped coefficients `AcI j k` are the digit lists of an exact `2`-adic
quotient computed by the kernel on packed integers (`Az`, a supplied plain computation); the identity
`Cc j k = (∏ S_i ^ v j k i) · AcI j k` is certified by a chain of products with the certified
power tables `Tl i e = S_i ^ e` (`coefI`), and the reductions at the roots by witnesses (`redI`).
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet Cert

/-- Extra parameters: exponent ranges, digit sizes of the power tables and of the partial products,
the size of the reduction witnesses and the witness function of the stripped coefficients. -/
structure IX where
  eT : ℕ → ℕ
  tT : ℕ → ℕ → ℕ
  tX : ℕ → ℕ → ℕ → ℕ
  tW : ℕ
  az : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ

/-- Coefficient bound of the power table entry `(i, e)`. -/
def IX.MT (X : IX) (i e : ℕ) : ℤ := if e = 0 then 1 else ((2 ^ (X.tT i e - 1) : ℕ) : ℤ)

lemma IX.MT_nonneg (X : IX) (i e : ℕ) : 0 ≤ X.MT i e := by
  unfold IX.MT; split_ifs
  · norm_num
  · exact Int.natCast_nonneg _

namespace Prof
variable (Pr : Prof) (X : IX)

/-- Packed boundary factor. -/
def Sz (i : ℕ) : List ℤ := (Pr.S i).map (evalListInt (Bq Pr.L))

/-- Packed powers of the boundary factors. -/
def Tz (i : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | e + 1 => rmul Pr.P (Pr.Sz i) (Tz i e)

/-- The power `S_i ^ e` as a digit list. -/
def Tl (i e : ℕ) : List (List ℤ) :=
  if e = 0 then [[1]] else dgs Pr.L (X.tT i e) (e * Pr.dS i + 1) (Pr.Tz i e)

def baseOK : Bool :=
  decide (1 ≤ Pr.P.length) && decide (0 < Pr.D) && decide (0 < Pr.L) && decide (0 < Pr.N)

/-- Certificate of the power table of the factor `i`. -/
def chkT (i : ℕ) : Bool :=
  decide ((Pr.S i).length ≤ Pr.P.length) &&
  allC (fun e =>
    decide (0 < X.tT i (e + 1)) && decide (X.tT i (e + 1) ≤ Pr.L) &&
    mks Pr.L (X.tT i (e + 1)) ((e + 1) * Pr.dS i + 1) (Pr.Tz i (e + 1)) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (qlBnd (Pr.S i)).dq (qlBnd (Pr.S i)).M (e * Pr.dS i + 1)
      (X.MT i e) ((e + 1) * Pr.dS i + 1) (X.MT i (e + 1)))) (X.eT i)

section Tables
variable {Pr X}
variable (hb : Pr.baseOK = true) {i : ℕ} (hT : Pr.chkT X i = true)
include hb hT

lemma Tl_shape : ∀ e ≤ X.eT i, QB (e * Pr.dS i + 1) (X.MT i e) (Pr.Tl X i e) ∧
    (Pr.Tl X i e).map (evalListInt (Bq Pr.L)) = Pr.Tz i e ∧ (Pr.Tz i e).length ≤ Pr.P.length
  | 0, _ => by
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      simp only [Tl, ite_true, List.mem_singleton] at hl
      subst hl
      simp [IX.MT]
    · simp [Tl, Tz, evalListInt]
    · simpa [Tz] using hb.1.1.1
  | e + 1, he => by
    have hbb := hb
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
    obtain ⟨⟨⟨hd1, hD⟩, hL⟩, -⟩ := hbb
    obtain ⟨-, -, ih3⟩ := Tl_shape e (Nat.le_of_succ_le he)
    simp only [chkT, Bool.and_eq_true, decide_eq_true_eq] at hT
    have hc := allC_spec hT.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ht0, htL⟩, hm⟩, -⟩ := hc
    obtain ⟨h1, h2⟩ := dgs_spec hL ht0 htL hm
    have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
    refine ⟨?_, ?_, ?_⟩
    · simpa [Tl, IX.MT, hne] using h1
    · simpa [Tl, hne] using h2
    · exact length_rmul_le _ hd1 _ _ ih3

lemma Tl_val {K : Type*} [CommRing K] (x q : K)
    (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0) :
    ∀ e ≤ X.eT i, qval x q (Pr.Tl X i e) = qval x q (Pr.S i) ^ e
  | 0, _ => by simp [Tl, qval, lev, evL1]
  | e + 1, he => by
    have hbb := hb
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
    obtain ⟨⟨⟨hd1, hD⟩, hL⟩, -⟩ := hbb
    obtain ⟨a1, a2, a3⟩ := Tl_shape hb hT e (Nat.le_of_succ_le he)
    obtain ⟨b1, b2, b3⟩ := Tl_shape hb hT (e + 1) he
    have hTT := hT
    simp only [chkT, Bool.and_eq_true, decide_eq_true_eq] at hTT
    have hc := allC_spec hTT.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hmul := mul_cert (L := Pr.L) hd1 hD (a := Pr.S i) (b := Pr.Tl X i e)
      (c := Pr.Tl X i (e + 1)) hTT.1
      (by rw [← List.length_map (f := evalListInt (Bq Pr.L)), a2]; exact a3)
      (by rw [← List.length_map (f := evalListInt (Bq Pr.L)), b2]; exact b3)
      (QB_qlBnd (Pr.S i)) a1 b1 (zmax_nonneg _) (X.MT_nonneg i e) (X.MT_nonneg i (e + 1))
      hc.2 (by rw [a2, b2]; rfl) x q hx
    rw [← hmul, Tl_val x q hx e (Nat.le_of_succ_le he), pow_succ, mul_comm]

end Tables

/-! ### The stripped coefficients (a supplied plain computation, certified afterwards) -/

/-- Packed `Cc j k`. -/
def Cz (j k : ℕ) : List ℤ := (Pr.Cc j k).map (evalListInt (Bq Pr.L))

/-- The packed stripped coefficient: the witness function applied to the packed factors
`S_i ^ v j k i` and the packed coefficient. -/
def Az (j k : ℕ) : List ℤ :=
  X.az j k ((List.range Pr.N).map fun i => Pr.Tz i (Pr.v j k i)) (Pr.Cz j k)

/-- The stripped coefficient: `Cc j k = (∏ S_i ^ v j k i) · AcI j k`. -/
def AcI (j k : ℕ) : List (List ℤ) := dgs Pr.L (X.tX j k 0) (Pr.lenA j k) (Pr.Az X j k)

/-! ### The certified chain -/

def nX (j k : ℕ) : ℕ → ℕ
  | 0 => Pr.lenA j k
  | i + 1 => nX j k i + Pr.v j k i * Pr.dS i

/-- Packed partial products `AcI j k · ∏_{i' < i} S_{i'} ^ v j k i'`. -/
def Xz (j k : ℕ) : ℕ → List ℤ
  | 0 => Pr.Az X j k
  | i + 1 => rmul Pr.P (Pr.Tz i (Pr.v j k i)) (Xz j k i)

def XL (j k i : ℕ) : List (List ℤ) :=
  if i < Pr.N then dgs Pr.L (X.tX j k i) (Pr.nX j k i) (Pr.Xz X j k i) else Pr.Cc j k

def nXX (j k i : ℕ) : ℕ := if i < Pr.N then Pr.nX j k i else (qlBnd (Pr.Cc j k)).dq

def MX (j k i : ℕ) : ℤ :=
  if i < Pr.N then ((2 ^ (X.tX j k i - 1) : ℕ) : ℤ) else (qlBnd (Pr.Cc j k)).M

/-- Witness check of the reduction of `AcI j k` at the root `t`. -/
def redchk (j k t : ℕ) : Bool :=
  decide ((lev (Pr.roots.getD t 0) (Pr.Az X j k) -
    evalListInt (Bq Pr.L) (Pr.abar j t k)) % (Pr.p : ℤ) = 0) &&
  Cert.mk Pr.L X.tW (Pr.lenA j k) ((lev (Pr.roots.getD t 0) (Pr.Az X j k) -
    evalListInt (Bq Pr.L) (Pr.abar j t k)) / (Pr.p : ℤ)) &&
  ((Pr.abar j t k).all fun c => decide (|c| ≤ (Pr.p : ℤ))) &&
  decide (0 < X.tW) && decide (X.tW ≤ Pr.L) &&
  decide (2 * (hornM |Pr.roots.getD t 0| ((2 ^ (X.tX j k 0 - 1) : ℕ) : ℤ) (Pr.Az X j k).length +
    ((Pr.p : ℤ) + (Pr.p : ℤ) * ((2 ^ (X.tW - 1) : ℕ) : ℤ))) < Bq Pr.L)

/-- All certificates for the coefficient `k` of `G_j`. -/
def chkK (j k : ℕ) : Bool :=
  decide (Pr.Xz X j k Pr.N = Pr.Cz j k) && decide ((Pr.Az X j k).length ≤ Pr.P.length) &&
  allC (fun i =>
    decide (0 < X.tX j k i) && decide (X.tX j k i ≤ Pr.L) && decide (Pr.v j k i ≤ X.eT i) &&
    mks Pr.L (X.tX j k i) (Pr.nX j k i) (Pr.Xz X j k i) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (Pr.v j k i * Pr.dS i + 1) (X.MT i (Pr.v j k i))
      (Pr.nXX j k i) (Pr.MX X j k i) (Pr.nXX j k (i + 1)) (Pr.MX X j k (i + 1)))) Pr.N &&
  allC (fun t => Pr.redchk X j k t) Pr.roots.length

/-- All heavy checks for `G_j`. -/
def heavyI (j : ℕ) : Bool :=
  Pr.baseOK && Pr.chkA j && allC (fun i => Pr.chkT X i) Pr.N &&
    allC (fun k => Pr.chkK X j k) (Pr.dh j + 1)

lemma MX_nonneg (j k i : ℕ) : 0 ≤ Pr.MX X j k i := by
  unfold MX; split_ifs
  · exact Int.natCast_nonneg _
  · exact zmax_nonneg _

section Chain
variable {Pr X}
variable (hb : Pr.baseOK = true) {j k : ℕ} (hK : Pr.chkK X j k = true)
include hb hK

lemma length_Xz : ∀ i, (Pr.Xz X j k i).length ≤ Pr.P.length
  | 0 => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at hK
    exact hK.1.1.2
  | i + 1 => by
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact length_rmul_le _ hb.1.1.1 _ _ (length_Xz i)

lemma XL_spec (i : ℕ) (hi : i ≤ Pr.N) : QB (Pr.nXX j k i) (Pr.MX X j k i) (Pr.XL X j k i) ∧
    (Pr.XL X j k i).map (evalListInt (Bq Pr.L)) = Pr.Xz X j k i := by
  have hbb := hb
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
  obtain ⟨⟨⟨hd1, hD⟩, hL⟩, -⟩ := hbb
  have hKK := hK
  simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at hKK
  obtain ⟨⟨⟨hN, -⟩, hall⟩, -⟩ := hKK
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · have hc := allC_spec hall i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨ht0, htL⟩, -⟩, hm⟩, -⟩ := hc
    simpa [XL, nXX, MX, hlt] using dgs_spec hL ht0 htL hm
  · refine ⟨?_, ?_⟩
    · simpa [XL, nXX, MX] using QB_qlBnd (Pr.Cc j k)
    · simpa [XL, Cz] using hN.symm

lemma chain {K : Type*} [CommRing K] (x q : K)
    (hT : allC (fun i => Pr.chkT X i) Pr.N = true)
    (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0) :
    ∀ i ≤ Pr.N, qval x q (Pr.XL X j k i) =
      monC (fun i => qval x q (Pr.S i)) (Pr.v j k) i * qval x q (Pr.XL X j k 0)
  | 0, _ => by simp [monC]
  | i + 1, hi => by
    have hbb := hb
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
    obtain ⟨⟨⟨hd1, hD⟩, hL⟩, -⟩ := hbb
    have hKK := hK
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at hKK
    obtain ⟨⟨-, hall⟩, -⟩ := hKK
    have hc := allC_spec hall i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hv⟩, -⟩, hk⟩ := hc
    have hTi := allC_spec hT i hi
    obtain ⟨t1, t2, t3⟩ := Tl_shape hb hTi (Pr.v j k i) hv
    obtain ⟨a1, a2⟩ := XL_spec hb hK i (Nat.le_of_succ_le hi)
    obtain ⟨b1, b2⟩ := XL_spec hb hK (i + 1) hi
    have hmul := mul_cert (L := Pr.L) hd1 hD (a := Pr.Tl X i (Pr.v j k i)) (b := Pr.XL X j k i)
      (c := Pr.XL X j k (i + 1))
      (by rw [← List.length_map (f := evalListInt (Bq Pr.L)), t2]; exact t3)
      (by rw [← List.length_map (f := evalListInt (Bq Pr.L)), a2]; exact length_Xz hb hK i)
      (by rw [← List.length_map (f := evalListInt (Bq Pr.L)), b2]; exact length_Xz hb hK (i + 1))
      t1 a1 b1 (X.MT_nonneg i _) (Pr.MX_nonneg X j k i) (Pr.MX_nonneg X j k (i + 1)) hk
      (by rw [t2, a2, b2]; rfl) x q hx
    rw [← hmul, Tl_val hb hTi x q hx _ hv, chain x q hT hx i (Nat.le_of_succ_le hi), monC]
    ring

end Chain

/-- `Cc j k = (∏ S_i ^ v j k i) · AcI j k` at every root of `P`. -/
theorem coefI {j k : ℕ} (hH : Pr.heavyI X j = true) (hk : k ≤ Pr.dh j) {K : Type*} [CommRing K]
    (x q : K) (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0) :
    qval x q (Pr.Cc j k) =
      monC (fun i => qval x q (Pr.S i)) (Pr.v j k) Pr.N * qval x q (Pr.AcI X j k) := by
  simp only [heavyI, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨hb, -⟩, hT⟩, hK⟩ := hH
  have hKk := allC_spec hK k (Nat.lt_succ_of_le hk)
  have hN : 0 < Pr.N := by
    have hbb := hb
    simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
    exact hbb.2
  have h := chain hb hKk x q hT hx Pr.N le_rfl
  have e1 : Pr.XL X j k Pr.N = Pr.Cc j k := by simp [XL]
  have e2 : Pr.XL X j k 0 = Pr.AcI X j k := by simp [XL, hN, AcI, nX, Xz]
  rwa [e1, e2] at h

/-- The reduction of `AcI j k` at the root `t` is the recorded list. -/
theorem redI {j k t : ℕ} (hH : Pr.heavyI X j = true) (hk : k ≤ Pr.dh j)
    (ht : t < Pr.roots.length) :
    (biP (Pr.AcI X j k)).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p))
        ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)) =
      (listToPolyInt (Pr.abar j t k)).map (Int.castRingHom (ZMod Pr.p)) := by
  simp only [heavyI, Bool.and_eq_true] at hH
  obtain ⟨⟨⟨hb, -⟩, -⟩, hK⟩ := hH
  have hKk := allC_spec hK k (Nat.lt_succ_of_le hk)
  have hbb := hb
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at hbb
  obtain ⟨⟨⟨hd1, hD⟩, hL⟩, hN⟩ := hbb
  have hKK := hKk
  simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at hKK
  obtain ⟨⟨-, hall⟩, hred⟩ := hKK
  have hc := allC_spec hall 0 hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ht0, htL⟩, -⟩, hm⟩, -⟩ := hc
  obtain ⟨a1, a2⟩ := dgs_spec hL ht0 htL hm
  have hr := allC_spec hred t ht
  simp only [redchk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩ := hr
  obtain ⟨w1, w2⟩ := dg_spec hL r4 r5 r2
  refine red_cert Pr.p (Pr.roots.getD t 0) (Bq Pr.L) (a := Pr.AcI X j k) a1
    (Int.natCast_nonneg _) (Pr.abar j t k) _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) r3 w1
    ?_ ?_
  · have e : (Pr.AcI X j k).map (evalListInt (Bq Pr.L)) = Pr.Az X j k := a2
    rw [e, w2, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r1)]
    ring
  · have e : (Pr.AcI X j k).length = (Pr.Az X j k).length := length_dgs _ _ _ _
    rw [e]
    exact r6

lemma AcI_len (j k : ℕ) : ∀ l ∈ Pr.AcI X j k, l.length ≤ Pr.lenA j k - 1 + 1 := by
  intro l hl
  have := dgs_len _ _ _ _ l hl
  omega

/-! ### Splitting by powers of `w` without a kernel check -/

lemma evL3_split {K : Type*} [CommRing K] (q h w : K) : ∀ (n : ℕ) (rows : List (List (List ℤ))),
    rows.length ≤ n → evL3 q h w rows = ∑ i ∈ Finset.range n, w ^ i * evL2 q h (rows.getD i [])
  | n, [], _ => by simp [evL3, evL2]
  | 0, r :: rs, hl => by simp at hl
  | n + 1, r :: rs, hl => by
    rw [Finset.sum_range_succ', evL3, evL3_split q h w n rs (by simpa using hl), Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma litVal_split {K : Type*} [CommRing K] (x q h w : K) (n : ℕ) : ∀ (a : Lit),
    (∀ rows ∈ a, rows.length ≤ n) →
      litVal x q h w a = ∑ i ∈ Finset.range n, w ^ i * litVal x q h w (wSlice i a)
  | [], _ => by simp [litVal, wSlice, lev]
  | rows :: as, hl => by
    have ih := litVal_split x q h w n as fun r hr => hl r (by simp [hr])
    simp only [litVal, wSlice, List.map_cons, lev] at ih ⊢
    rw [ih, evL3_split q h w n rows (hl rows (by simp)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [evL3]
    ring

/-- The march polynomial `F_m` has at most `wn m` coefficients in `w` (a check on the spine). -/
def wOK (m : ℕ) : Bool := (Pr.F m).all fun rows => decide (rows.length ≤ wn m)

section VanishI
variable {K : Type*} [Field K] (x q h w : K)

lemma split3I {m : ℕ} (hm : m ≤ 3) (hS : Pr.wOK m = true)
    (hF : litVal x q h w (Pr.F m) = 0) :
    evK x q h w (Pr.fS m 2) * w ^ 2 + evK x q h w (Pr.fS m 1) * w + evK x q h w (Pr.fS m 0) = 0 := by
  have h1 := litVal_split x q h w 3 (Pr.F m) fun rows hr => by
    have := List.all_eq_true.mp hS rows hr
    simpa [wn, hm] using this
  rw [hF] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  simp only [fS, evK_lit]
  linear_combination -h1

lemma split5I {m : ℕ} (hm : ¬ m ≤ 3) (hS : Pr.wOK m = true)
    (hF : litVal x q h w (Pr.F m) = 0) :
    evK x q h w (Pr.fS m 0) + evK x q h w (Pr.fS m 1) * w + evK x q h w (Pr.fS m 2) * w ^ 2 +
      evK x q h w (Pr.fS m 3) * w ^ 3 + evK x q h w (Pr.fS m 4) * w ^ 4 = 0 := by
  have h1 := litVal_split x q h w 5 (Pr.F m) fun rows hr => by
    have := List.all_eq_true.mp hS rows hr
    simpa [wn, hm] using this
  rw [hF] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  simp only [fS, evK_lit]
  linear_combination -h1

lemma resE_eq_zeroI (j : ℕ) (hj : j = 3 ∨ 3 < j) (hS2 : Pr.wOK 2 = true)
    (hSj : Pr.wOK j = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hFj : litVal x q h w (Pr.F j) = 0) :
    evK x q h w (Pr.resE j) = 0 := by
  have h2 := Pr.split3I x q h w (by norm_num) hS2 hF2
  have e2 : evK x q h w (E.int 2) = 2 := by simp
  rcases hj with rfl | hj
  · have h3 := Pr.split3I x q h w le_rfl hSj hFj
    have : evK x q h w (Pr.resE 3) = resG2 (evK x q h w (E.int 2)) (evK x q h w (Pr.fS 2 2))
        (evK x q h w (Pr.fS 2 1)) (evK x q h w (Pr.fS 2 0)) (evK x q h w (Pr.fS 3 0))
        (evK x q h w (Pr.fS 3 1)) (evK x q h w (Pr.fS 3 2)) := by
      simp only [resE, ite_true]; rfl
    rw [this, e2]
    exact resG2_eq_zero _ _ _ _ _ _ w h2 (by linear_combination h3)
  · have h5 := Pr.split5I x q h w (by omega) hSj hFj
    have : evK x q h w (Pr.resE j) = resG4 (evK x q h w (E.int 2)) (evK x q h w (Pr.fS 2 2))
        (evK x q h w (Pr.fS 2 1)) (evK x q h w (Pr.fS 2 0)) (evK x q h w (Pr.fS j 0))
        (evK x q h w (Pr.fS j 1)) (evK x q h w (Pr.fS j 2)) (evK x q h w (Pr.fS j 3))
        (evK x q h w (Pr.fS j 4)) := by
      simp only [resE, show ¬ j = 3 by omega, ite_false]; rfl
    rw [this, e2]
    exact resG4_eq_zero _ _ _ _ _ _ _ _ w h2 h5

lemma sumAI (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0)
    (j : ℕ) (hj : j = 3 ∨ 3 < j) (hS2 : Pr.wOK 2 = true) (hSj : Pr.wOK j = true)
    (hA : Pr.chkA j = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hFj : litVal x q h w (Pr.F j) = 0) :
    lev h ((List.range (Pr.dh j + 1)).map fun k => qval x q (Pr.Cc j k)) = 0 := by
  have h1 := chk_sound hA x q h w hx
  rw [evK_sub, Pr.resE_eq_zeroI x q h w j hj hS2 hSj hF2 hFj, evK_sum, List.map_map] at h1
  have h2 := sum_range_eq_lev h (fun k => qval x q (Pr.Cc j k)) (Pr.dh j + 1)
  have h3 : (evK x q h w ∘ fun k => E.ql (Pr.Cc j k) * E.lit (hPow k)) =
      fun k => qval x q (Pr.Cc j k) * h ^ k := by
    funext k; simp
  rw [h3] at h1
  rw [← h2]
  linear_combination -h1

end VanishI

/-- The weighted Sylvester determinant of `(G_3, G_j)` in `ℤ[α][u]`. -/
noncomputable def detI (j : ℕ) : ℤ[X][X] :=
  (wmat (Pr.W j) (fun k => biP (Pr.AcI X 3 k)) (fun k => biP (Pr.AcI X j k))
    (fun i => biP (Pr.S i))).det

/-- **Vanishing of the weighted Sylvester determinant** at a point where `F_2, F_3, F_j` vanish
and no boundary factor does. -/
theorem detI_eval_eq_zero {K : Type*} [Field K] (x q h w : K)
    (hx : x ^ Pr.P.length + lev x (Pr.P.map (Int.cast : ℤ → K)) = 0)
    (j : ℕ) (hj : 3 < j) (hmn : Pr.dh 3 ≠ 0 ∨ Pr.dh j ≠ 0)
    (hS2 : Pr.wOK 2 = true) (hS3 : Pr.wOK 3 = true) (hSj : Pr.wOK j = true)
    (hH3 : Pr.heavyI X 3 = true) (hHj : Pr.heavyI X j = true) (hW : (Pr.W j).ok = true)
    (hF2 : litVal x q h w (Pr.F 2) = 0) (hF3 : litVal x q h w (Pr.F 3) = 0)
    (hFj : litVal x q h w (Pr.F j) = 0)
    (hs : ∀ i < Pr.N, qval x q (Pr.S i) ≠ 0) :
    (Pr.detI X j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0 := by
  have hA3 : Pr.chkA 3 = true := by
    simp only [heavyI, Bool.and_eq_true] at hH3; exact hH3.1.1.2
  have hAj : Pr.chkA j = true := by
    simp only [heavyI, Bool.and_eq_true] at hHj; exact hHj.1.1.2
  have hbi : ∀ comps, eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) q (biP comps) =
      qval x q comps := by
    intro comps; rw [coe_eval₂RingHom, eval₂_biP]
  show eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) q (Pr.detI X j) = 0
  rw [detI, map_det_wmat]
  simp only [hbi]
  refine wmat_det_eq_zero (Pr.W j) hW hmn _ _ _ hs
    ((List.range (Pr.dh 3 + 1)).map fun k => qval x q (Pr.Cc 3 k))
    ((List.range (Pr.dh j + 1)).map fun k => qval x q (Pr.Cc j k))
    (by simp [W]) (by simp [W]) ?_ ?_ h
    (Pr.sumAI x q h w hx 3 (Or.inl rfl) hS2 hS3 hA3 hF2 hF3)
    (Pr.sumAI x q h w hx j (Or.inr hj) hS2 hSj hAj hF2 hFj)
  · intro k hk
    have hk' : k < Pr.dh 3 + 1 := Nat.lt_succ_of_le hk
    rw [getD_map_range _ _ _ _ hk']
    exact Pr.coefI X hH3 hk x q hx
  · intro k hk
    have hk' : k < Pr.dh j + 1 := Nat.lt_succ_of_le hk
    rw [getD_map_range _ _ _ _ hk']
    exact Pr.coefI X hHj hk x q hx

theorem natDegree_detI_le (j Nb : ℕ) (hc : Pr.degChk j Nb = true) :
    (Pr.detI X j).natDegree ≤ Nb := by
  simp only [degChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  refine natDegree_wmat_det_le (Pr.W j) _ _ _ _ _ Pr.dS (Pr.rho j) (Pr.gam j) Nb
    (fun k _ => natDegree_biP_le _ _ (Pr.AcI_len X 3 k))
    (fun k _ => natDegree_biP_le _ _ (Pr.AcI_len X j k)) (fun i hi => ?_) h2 h3
  refine natDegree_biP_le _ _ fun l hl => ?_
  have := List.all_eq_true.mp (allC_spec h1 i hi) l hl
  simpa using this

/-! ### Reduction at the roots -/

/-- **Reduction of the determinant** at the root `t`, from the heavy checks and the packed
determinant check. -/
theorem detI_map (j t : ℕ) (ht : t < Pr.roots.length) (Q : DetI.DP) (hQ : Q.p = Pr.p)
    (hH3 : Pr.heavyI X 3 = true) (hHj : Pr.heavyI X j = true) (cop : List ℤ)
    (hd : DetI.dchk (Pr.W j) Q (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) cop = true) :
    (Pr.detI X j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p))
        ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  obtain ⟨p, L, n, tE, tw, tD, Ld, ks, eM⟩ := Q
  simp only at hQ
  subst hQ
  exact DetI.detI_sound (W := Pr.W j)
    (mapRingHom (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p)))
    (fun k => biP (Pr.AcI X 3 k)) (fun k => biP (Pr.AcI X j k)) (fun i => biP (Pr.S i))
    (fun k hk => by rw [coe_mapRingHom]; exact Pr.redI X hH3 hk ht)
    (fun k hk => by rw [coe_mapRingHom]; exact Pr.redI X hHj hk ht)
    (fun i _ => by rw [coe_mapRingHom, map_biP_redP]; rfl) cop hd

/-- **Reduction of the scaled determinant** at the root `t`. -/
theorem map_scaled_detI (j t : ℕ) (ht : t < Pr.roots.length) (Q : DetI.DP) (hQ : Q.p = Pr.p)
    (cop : List ℤ) (lam : ℤ) (c : ℤ[X]) (ρ : ZMod Pr.p)
    (hρ : ((Pr.roots.getD t 0 : ℤ) : ZMod Pr.p) = ρ)
    (hH3 : Pr.heavyI X 3 = true) (hHj : Pr.heavyI X j = true)
    (hd : DetI.dchk (Pr.W j) Q (Pr.abar 3 t) (Pr.abar j t) (Pr.sbar t) (cop.map (lam * ·)) = true)
    (hu : c.eval₂ (Int.castRingHom (ZMod Pr.p)) ρ * (lam : ZMod Pr.p) = 1) :
    (C c * Pr.detI X j).map (eval₂RingHom (Int.castRingHom (ZMod Pr.p)) ρ) =
      (listToPolyInt cop).map (Int.castRingHom (ZMod Pr.p)) := by
  subst hρ
  rw [Polynomial.map_mul, Polynomial.map_C, Pr.detI_map X j t ht Q hQ hH3 hHj _ hd,
    listToPolyInt_map_mul, Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← C_mul,
    coe_eval₂RingHom, eq_intCast, hu, C_1, one_mul]

theorem eval₂_scaled_detI {K : Type*} [CommRing K] (j : ℕ) (c : ℤ[X]) (x q : K)
    (h : (Pr.detI X j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0) :
    (C c * Pr.detI X j).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = 0 := by
  rw [eval₂_mul, h, mul_zero]

theorem natDegree_scaled_detI_le (j Nb : ℕ) (c : ℤ[X]) (hc : Pr.degChk j Nb = true) :
    (C c * Pr.detI X j).natDegree ≤ Nb :=
  (natDegree_C_mul_le _ _).trans (Pr.natDegree_detI_le X j Nb hc)

end Prof
end Elim
end Saari.EqualMass
