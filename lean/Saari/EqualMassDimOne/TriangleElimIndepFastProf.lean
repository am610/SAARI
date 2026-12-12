import Saari.EqualMassDimOne.TriangleElimIndepFast
import Saari.EqualMassDimOne.TriangleElimIndepPk

/-!
# Equal-Mass, dimension one: the heavy checks of a profile on packed integers

`heavyI_of_fast`: the original heavy check `Prof.heavyI` follows from checks that the kernel
evaluates without list passes:

* the `w`-resultant is evaluated on annotated expressions (`resEA`, packed literals read by linear
  loops, supplied bounds);
* its `h`-slices are the canonical digits of the packed value (`slT`, mask tests `sliceChk`), so the
  coefficient lists `Prof.Cc` are never formed;
* the power tables are lists built once (`TzAll`), and the stripped coefficient and its chain of
  partial products are bound once per coefficient (`chkKF`).
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace Fast
open RP ElimDet Cert

/-- Extra data of the fast checks: packed march literals, shapes of their `w`-slices and the digit
sizes of the coefficients of the resultants. -/
structure FX where
  pl : ℕ → PLitE
  bq : ℕ → ℕ → ℕ
  bh : ℕ → ℕ → ℕ
  bm : ℕ → ℕ → ℕ
  tC : ℕ → ℕ → ℕ

/-- `[x, f x, …, f^[n-1] x]`. -/
def iterL {α : Type} (f : α → α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, x => x :: iterL f n (f x)

lemma iterL_getD {α : Type} (f : α → α) (d : α) : ∀ (n : ℕ) (x : α) (i : ℕ), i < n →
    (iterL f n x).getD i d = f^[i] x
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, x, 0, _ => rfl
  | n + 1, x, i + 1, h => by
    show (iterL f n (f x)).getD i d = f^[i + 1] x
    rw [iterL_getD f d n (f x) i (Nat.lt_of_succ_lt_succ h)]
    rfl

/-- `[x, f e x, f (e+1) (f e x), …]` (`n` terms). -/
def iterI {α : Type} (f : ℕ → α → α) : ℕ → ℕ → α → List α
  | 0, _, _ => []
  | n + 1, e, x => x :: iterI f n (e + 1) (f e x)

lemma iterI_eq {α : Type} (f : ℕ → α → α) (g : α → α) (h : ∀ e x, f e x = g x) :
    ∀ (n e : ℕ) (x : α), iterI f n e x = iterL g n x
  | 0, _, _ => rfl
  | n + 1, e, x => by
    show x :: iterI f n (e + 1) (f e x) = x :: iterL g n (g x)
    rw [h, iterI_eq f g h n]

lemma allC_of {f : ℕ → Bool} : ∀ {N : ℕ}, (∀ i < N, f i = true) → allC f N = true
  | 0, _ => rfl
  | N + 1, h => by
    simp only [allC, Bool.and_eq_true]
    exact ⟨allC_of fun i hi => h i (Nat.lt_succ_of_lt hi), h N (Nat.lt_succ_self N)⟩

lemma EA.length_z {P : List ℤ} {L D H : ℕ} (hd1 : 1 ≤ P.length) (hD : 0 < D) (X : EA P L D H) :
    X.z.length ≤ P.length := by
  obtain ⟨h1, -, -, h4⟩ := struct_sound L H hd1 hD X.e X.hok
  rw [← X.hz, ← h1, List.length_map]
  exact h4

/-- Sum of a list of annotated expressions (mirror of `E.sum`). -/
def sumL {P : List ℤ} {L D H : ℕ} : List (EA P L D H) → EA P L D H
  | [] => zeroLeaf
  | [a] => a
  | a :: b :: l => a + sumL (b :: l)

lemma sumL_e {P : List ℤ} {L D H : ℕ} : ∀ l : List (EA P L D H),
    (sumL l).e = E.sum (l.map fun a => a.e)
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show a.e + (sumL (b :: l)).e = _
    rw [sumL_e (b :: l)]
    rfl

lemma mbnd_mono (P : List ℤ) (na : ℕ) {Ma : ℤ} (hMa : 0 ≤ Ma) {nb nb' nc nc' : ℕ}
    {Mb Mb' Mc Mc' : ℤ} (hnb : nb ≤ nb') (hMb0 : 0 ≤ Mb) (hMb : Mb ≤ Mb') (hnc : nc ≤ nc')
    (hMc : Mc ≤ Mc') : BLe (mbnd P na Ma nb Mb nc Mc) (mbnd P na Ma nb' Mb' nc' Mc') :=
  BLe.join (BLe.mulB (by have := pmax_nonneg P; linarith) _
    (BLe.prod (BLe.refl _) ⟨hnb, hnb, le_rfl, hMb⟩ hMa hMb0)) ⟨hnc, hnc, le_rfl, hMc⟩

section Defs
variable (Pr : Prof) (X : IX) (Y : FX)

/-! ### The resultant -/

/-- Condition of the leaf `fS m i`. -/
def leafC (m i : ℕ) : Bool :=
  decide (0 < Pr.L) && decide ((Y.pl m).2.length ≤ Pr.P.length) &&
    fsChk Pr.D (Y.pl m) i (Y.bq m i) (Y.bh m i) (Y.bm m i)

/-- The `w^i`-coefficient of `F_m` as an annotated leaf. -/
def fsL (m i : ℕ) : EA Pr.P Pr.L Pr.D Pr.H := fsLeaf (Y.pl m) i (Y.bq m i) (Y.bh m i) (Y.bm m i)

/-- Condition of the constant leaf `2`. -/
def twoC : Bool :=
  decide (([[[[2]]]] : Lit).length ≤ Pr.P.length) && decide (litQ [[[[2]]]] ≤ Pr.D)

/-- All leaf conditions of the resultant of `F_2` and `F_j`. -/
def leafOK (j : ℕ) : Bool :=
  twoC Pr && leafC Pr Y 2 0 && leafC Pr Y 2 1 && leafC Pr Y 2 2 && leafC Pr Y j 0 &&
    leafC Pr Y j 1 && leafC Pr Y j 2 && leafC Pr Y j 3 && leafC Pr Y j 4

/-- The `w`-resultant of `F_2` and `F_j` on annotated expressions. -/
def resEA (j : ℕ) : EA Pr.P Pr.L Pr.D Pr.H :=
  if j = 3 then
    resG2 (slowLeaf [[[[2]]]]) (fsL Pr Y 2 2) (fsL Pr Y 2 1) (fsL Pr Y 2 0) (fsL Pr Y 3 0)
      (fsL Pr Y 3 1) (fsL Pr Y 3 2)
  else
    resG4 (slowLeaf [[[[2]]]]) (fsL Pr Y 2 2) (fsL Pr Y 2 1) (fsL Pr Y 2 0) (fsL Pr Y j 0)
      (fsL Pr Y j 1) (fsL Pr Y j 2) (fsL Pr Y j 3) (fsL Pr Y j 4)

/-- Packed resultant. -/
def VF (j : ℕ) : List ℤ := (resEA Pr Y j).z

/-- `h`-slices of the packed resultant, per `α`-component (canonical digits). -/
def slT (j : ℕ) : List (List ℤ) :=
  (VF Pr Y j).map (dg (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1))

/-- Packed coefficient of `h^k` in `G_j`. -/
def CzF (j k : ℕ) : List ℤ := (slT Pr Y j).map fun sl => sl.getD k 0

/-- Mask tests of the slices. -/
def sliceChk (j : ℕ) : Bool :=
  decide (1 < Pr.L * Pr.D) &&
  (VF Pr Y j).all (mk (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1)) &&
  allC (fun k => decide (0 < Y.tC j k) && decide (Y.tC j k < Pr.L) &&
    mks Pr.L (Y.tC j k) (Pr.lenC j k) (CzF Pr Y j k)) (Pr.dh j + 1)

/-- Condition of the leaf `Cc j k`. -/
def ccC (j k : ℕ) : Bool :=
  Pr.baseOK && leafOK Pr Y j && sliceChk Pr Y j && decide (k ≤ Pr.dh j)

end Defs

section Slices
variable {Pr : Prof} {Y : FX} (hF : ∀ m, Pr.F m = unpackLitE (Y.pl m))
include hF

lemma fsL_e {m i : ℕ} (h : leafC Pr Y m i = true) : (fsL Pr Y m i).e = Pr.fS m i := by
  rw [fsL, fsLeaf_e h, Prof.fS, hF]

lemma resEA_e {j : ℕ} (h : leafOK Pr Y j = true) : (resEA Pr Y j).e = Pr.resE j := by
  simp only [leafOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h2, a0⟩, a1⟩, a2⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  unfold resEA Prof.resE
  split_ifs with hj
  · subst hj
    rw [EA.resG2_e, slowLeaf_e h2, fsL_e hF a2, fsL_e hF a1, fsL_e hF a0, fsL_e hF b0,
      fsL_e hF b1, fsL_e hF b2]
    rfl
  · rw [EA.resG4_e, slowLeaf_e h2, fsL_e hF a2, fsL_e hF a1, fsL_e hF a0, fsL_e hF b0,
      fsL_e hF b1, fsL_e hF b2, fsL_e hF b3, fsL_e hF b4]
    rfl

lemma resZ_eq {j : ℕ} (h : leafOK Pr Y j = true) : Pr.resZ j = VF Pr Y j := by
  rw [Prof.resZ, ← resEA_e hF h]
  exact (resEA Pr Y j).hz

lemma hsl_eq {j : ℕ} (hl : leafOK Pr Y j = true) (hs : sliceChk Pr Y j = true) :
    Pr.hsl j = slT Pr Y j := by
  simp only [sliceChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨h1, hV⟩, -⟩ := hs
  rw [Prof.hsl, resZ_eq hF hl, slT]
  exact List.map_congr_left fun V hV' => bdZ_eq_dg (by omega) (by omega) (hV V hV')

lemma Cc_eq {j k : ℕ} (h : ccC Pr Y j k = true) :
    Pr.Cc j k = dgs Pr.L (Y.tC j k) (Pr.lenC j k) (CzF Pr Y j k) := by
  simp only [ccC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hl⟩, hs⟩, hk⟩ := h
  have hh := hsl_eq hF hl hs
  simp only [sliceChk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hk' := allC_spec hs.2 k (Nat.lt_succ_of_le hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, mks, List.all_eq_true] at hk'
  obtain ⟨⟨t0, tL⟩, hm⟩ := hk'
  rw [Prof.Cc, hh, dgs, CzF, List.map_map]
  refine List.map_congr_left fun sl hsl => ?_
  simp only [Function.comp_apply]
  exact bdZ_eq_dg t0 tL (hm _ (List.mem_map_of_mem (f := fun sl => sl.getD k 0) hsl))

lemma Cc_spec {j k : ℕ} (h : ccC Pr Y j k = true) :
    QB (Pr.lenC j k) ((2 ^ (Y.tC j k - 1) : ℕ) : ℤ) (Pr.Cc j k) ∧
      (Pr.Cc j k).map (evalListInt (Bq Pr.L)) = CzF Pr Y j k := by
  rw [Cc_eq hF h]
  simp only [ccC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -⟩, hs⟩, hk⟩ := h
  simp only [sliceChk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hk' := allC_spec hs.2 k (Nat.lt_succ_of_le hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨t0, tL⟩, hm⟩ := hk'
  exact dgs_spec (by omega) t0 tL.le hm

lemma Cc_len {j k : ℕ} (h : ccC Pr Y j k = true) : (Pr.Cc j k).length ≤ Pr.P.length := by
  rw [Cc_eq hF h, length_dgs, CzF, List.length_map, slT, List.length_map, VF]
  simp only [ccC, Prof.baseOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact EA.length_z h.1.1.1.1.1.1 h.1.1.1.1.1.2 _

end Slices

section DefsA
variable (Pr : Prof) (X : IX) (Y : FX) (hF : ∀ m, Pr.F m = unpackLitE (Y.pl m))

/-- The coefficient `Cc j k` as an annotated leaf: packed value `CzF j k`, supplied shape. -/
def ccLeaf (j k : ℕ) : EA Pr.P Pr.L Pr.D Pr.H :=
  if h : ccC Pr Y j k = true then
    qlLeaf (Pr.Cc j k) (CzF Pr Y j k) (Pr.lenC j k) ((2 ^ (Y.tC j k - 1) : ℕ) : ℤ)
      (Cc_spec hF h).2 (Cc_len hF h) (Cc_spec hF h).1 (Int.natCast_nonneg _)
  else zeroLeaf

/-- Condition of the leaf `h^k`. -/
def hpC (k : ℕ) : Bool :=
  decide ((hPow k).length ≤ Pr.P.length) && decide (litQ (hPow k) ≤ Pr.D)

def sumOK (j : ℕ) : Bool := allC (fun k => hpC Pr k) (Pr.dh j + 1)

/-- `G_j - ∑ Cc j k · h^k` on annotated expressions. -/
def XA (j : ℕ) : EA Pr.P Pr.L Pr.D Pr.H :=
  resEA Pr Y j - sumL ((List.range (Pr.dh j + 1)).map fun k =>
    ccLeaf Pr Y hF j k * slowLeaf (hPow k))

/-- The zero test of `chkA` on the packed value with the supplied bound. -/
def chkAF (j : ℕ) : Bool :=
  decide (1 ≤ Pr.P.length) && decide (0 < Pr.D) && decide (0 < Pr.H) &&
    kronOK Pr.L Pr.D Pr.H (XA Pr Y hF j).b && (XA Pr Y hF j).z.all (fun z => decide (z = 0))

/-- The part of the fast heavy check that concerns the resultant and its slices. -/
def partA (j : ℕ) : Bool :=
  Pr.baseOK && leafOK Pr Y j && sliceChk Pr Y j && sumOK Pr j && chkAF Pr Y hF j

/-! ### Tables -/

/-- All powers `S_i ^ e`, `e ≤ eT i` (packed; products by `Pk.rmulC`). -/
def TzTab (i : ℕ) : List (List ℤ) :=
  iterI (fun e t => Pk.rmulC Pr.P (Pr.L * (Pr.dS i + 1)) (Pr.L * (e * Pr.dS i + 1)) (Pr.Sz i) t)
    (X.eT i + 1) 0 [1]

def TzAll : List (List (List ℤ)) := (List.range Pr.N).map (TzTab Pr X)

/-- `chkT` with the table. -/
def chkTF (T : List (List (List ℤ))) (i : ℕ) : Bool :=
  decide ((Pr.S i).length ≤ Pr.P.length) &&
  allC (fun e =>
    decide (0 < X.tT i (e + 1)) && decide (X.tT i (e + 1) ≤ Pr.L) &&
    mks Pr.L (X.tT i (e + 1)) ((e + 1) * Pr.dS i + 1) ((T.getD i []).getD (e + 1) []) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (qlBnd (Pr.S i)).dq (qlBnd (Pr.S i)).M (e * Pr.dS i + 1)
      (X.MT i e) ((e + 1) * Pr.dS i + 1) (X.MT i (e + 1)))) (X.eT i)

/-- All power-table certificates. -/
def chkTall : Bool :=
  let T := TzAll Pr X
  allC (fun i => chkTF Pr X T i) Pr.N

/-! ### Stripped coefficients -/

/-- The chain of partial products `[Xz 0, …, Xz n]` from `x = Xz i` (products by `Pk.rmulC`). -/
def xzL (T : List (List (List ℤ))) (j k : ℕ) : ℕ → ℕ → List ℤ → List (List ℤ)
  | 0, _, x => [x]
  | n + 1, i, x => x :: xzL T j k n (i + 1)
      (Pk.rmulC Pr.P (Pr.L * (Pr.v j k i * Pr.dS i + 1)) (Pr.L * Pr.nX j k i)
        ((T.getD i []).getD (Pr.v j k i) []) x)

def nXF (j k i : ℕ) : ℕ := if i < Pr.N then Pr.nX j k i else Pr.lenC j k

def MXF (j k i : ℕ) : ℤ :=
  if i < Pr.N then ((2 ^ (X.tX j k i - 1) : ℕ) : ℤ) else ((2 ^ (Y.tC j k - 1) : ℕ) : ℤ)

/-- `redchk` with the stripped coefficient as an argument. -/
def redchkF (j k t : ℕ) (az : List ℤ) : Bool :=
  decide ((lev (Pr.roots.getD t 0) az -
    evalListInt (Bq Pr.L) (Pr.abar j t k)) % (Pr.p : ℤ) = 0) &&
  Cert.mk Pr.L X.tW (Pr.lenA j k) ((lev (Pr.roots.getD t 0) az -
    evalListInt (Bq Pr.L) (Pr.abar j t k)) / (Pr.p : ℤ)) &&
  ((Pr.abar j t k).all fun c => decide (|c| ≤ (Pr.p : ℤ))) &&
  decide (0 < X.tW) && decide (X.tW ≤ Pr.L) &&
  decide (2 * (hornM |Pr.roots.getD t 0| ((2 ^ (X.tX j k 0 - 1) : ℕ) : ℤ) az.length +
    ((Pr.p : ℤ) + (Pr.p : ℤ) * ((2 ^ (X.tW - 1) : ℕ) : ℤ))) < Bq Pr.L)

/-- `chkK` with the tables, the packed coefficient bound once and supplied bounds. -/
def chkKF (T : List (List (List ℤ))) (j k : ℕ) : Bool :=
  let cz := CzF Pr Y j k
  let az := X.az j k ((List.range Pr.N).map fun i => (T.getD i []).getD (Pr.v j k i) []) cz
  let xl := xzL Pr T j k Pr.N 0 az
  decide (xl.getD Pr.N [] = cz) && decide (az.length ≤ Pr.P.length) &&
  allC (fun i =>
    decide (0 < X.tX j k i) && decide (X.tX j k i ≤ Pr.L) && decide (Pr.v j k i ≤ X.eT i) &&
    mks Pr.L (X.tX j k i) (Pr.nX j k i) (xl.getD i []) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (Pr.v j k i * Pr.dS i + 1) (X.MT i (Pr.v j k i))
      (nXF Pr j k i) (MXF Pr X Y j k i) (nXF Pr j k (i + 1)) (MXF Pr X Y j k (i + 1)))) Pr.N &&
  allC (fun t => redchkF Pr X j k t az) Pr.roots.length

/-- All coefficient certificates of `G_j`. -/
def chkKall (j : ℕ) : Bool :=
  let T := TzAll Pr X
  allC (fun k => chkKF Pr X Y T j k) (Pr.dh j + 1)

end DefsA

section Sound
variable {Pr : Prof} {X : IX} {Y : FX} (hF : ∀ m, Pr.F m = unpackLitE (Y.pl m))

lemma ccLeaf_e {j k : ℕ} (h : ccC Pr Y j k = true) :
    (ccLeaf Pr Y hF j k).e = E.ql (Pr.Cc j k) := by
  unfold ccLeaf
  split
  · rfl
  · contradiction

theorem chkA_of {j : ℕ} (h : partA Pr Y hF j = true) : Pr.chkA j = true := by
  simp only [partA, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hl⟩, hs⟩, hp⟩, hA⟩ := h
  have he : (XA Pr Y hF j).e = Pr.resE j - E.sum ((List.range (Pr.dh j + 1)).map fun k =>
      E.ql (Pr.Cc j k) * E.lit (hPow k)) := by
    unfold XA
    rw [EA.sub_e, resEA_e hF hl, sumL_e, List.map_map]
    congr 2
    refine List.map_congr_left fun k hk => ?_
    have hk' : k < Pr.dh j + 1 := List.mem_range.mp hk
    have hc : ccC Pr Y j k = true := by
      simp only [ccC, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hb, hl⟩, hs⟩, Nat.le_of_lt_succ hk'⟩
    simp only [Function.comp_apply, EA.mul_e]
    rw [ccLeaf_e hF hc, slowLeaf_e (allC_spec hp k hk')]
  rw [Prof.chkA, ← he]
  exact chk_of_EA _ hA

lemma Tz_iter (i : ℕ) : ∀ e, Pr.Tz i e = (fun t => rmul Pr.P (Pr.Sz i) t)^[e] [1]
  | 0 => rfl
  | e + 1 => by
    rw [Function.iterate_succ_apply', ← Tz_iter i e]
    rfl

lemma TzAll_getD {i e : ℕ} (hi : i < Pr.N) (he : e ≤ X.eT i) :
    ((TzAll Pr X).getD i []).getD e [] = Pr.Tz i e := by
  rw [TzAll, getD_map_range _ _ _ _ hi, TzTab,
    iterI_eq _ (fun t => rmul Pr.P (Pr.Sz i) t) (fun e x => Pk.rmulC_eq _ _ _ _ _),
    iterL_getD _ _ _ _ _ (Nat.lt_succ_of_le he), Tz_iter]

theorem chkT_of (h : chkTall Pr X = true) : allC (fun i => Pr.chkT X i) Pr.N = true := by
  refine allC_of fun i hi => ?_
  have hi' := allC_spec h i hi
  simp only [chkTF, Bool.and_eq_true] at hi'
  simp only [Prof.chkT, Bool.and_eq_true]
  refine ⟨hi'.1, allC_of fun e he => ?_⟩
  have := allC_spec hi'.2 e he
  rwa [TzAll_getD hi (Nat.succ_le_of_lt he)] at this

lemma xzL_getD {j k : ℕ} (hv : ∀ i < Pr.N, Pr.v j k i ≤ X.eT i) : ∀ (m n i0 : ℕ), m ≤ n →
    i0 + m ≤ Pr.N →
    (xzL Pr (TzAll Pr X) j k n i0 (Pr.Xz X j k i0)).getD m [] = Pr.Xz X j k (i0 + m)
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, _ => rfl
  | m + 1, 0, _, h, _ => absurd h (by omega)
  | m + 1, n + 1, i0, h, h' => by
    show (xzL Pr (TzAll Pr X) j k n (i0 + 1) (Pk.rmulC Pr.P _ _
      (((TzAll Pr X).getD i0 []).getD (Pr.v j k i0) []) (Pr.Xz X j k i0))).getD m [] = _
    rw [Pk.rmulC_eq, TzAll_getD (by omega) (hv i0 (by omega))]
    have key := xzL_getD hv m n (i0 + 1) (by omega) (by omega)
    rw [show Pr.Xz X j k (i0 + 1) = rmul Pr.P (Pr.Tz i0 (Pr.v j k i0)) (Pr.Xz X j k i0) from rfl]
      at key
    rw [key]
    congr 1
    omega

lemma nXX_le {j k : ℕ} {M : ℤ} (hQB : QB (Pr.lenC j k) M (Pr.Cc j k)) (i : ℕ) :
    Pr.nXX j k i ≤ nXF Pr j k i := by
  unfold Prof.nXX nXF
  split_ifs
  · exact le_rfl
  · exact fmax_le _ fun c hc => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
      exact (hQB l hl).1

lemma MX_le {j k : ℕ} (hQB : QB (Pr.lenC j k) ((2 ^ (Y.tC j k - 1) : ℕ) : ℤ) (Pr.Cc j k))
    (i : ℕ) : Pr.MX X j k i ≤ MXF Pr X Y j k i := by
  unfold Prof.MX MXF
  split_ifs
  · exact le_rfl
  · refine zmax_le (Int.natCast_nonneg _) _ fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    refine zmax_le (Int.natCast_nonneg _) _ fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    exact (hQB l hl).2 c hc

lemma redchk_eq (j k t : ℕ) : Pr.redchk X j k t = redchkF Pr X j k t (Pr.Az X j k) := rfl

include hF in
theorem chkK_of {j k : ℕ} (hc : ccC Pr Y j k = true)
    (h : chkKF Pr X Y (TzAll Pr X) j k = true) : Pr.chkK X j k = true := by
  obtain ⟨hQB, hCz⟩ := Cc_spec hF hc
  have hCz' : Pr.Cz j k = CzF Pr Y j k := hCz
  have hN : 0 < Pr.N := by
    simp only [ccC, Prof.baseOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.2
  unfold chkKF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hv : ∀ i < Pr.N, Pr.v j k i ≤ X.eT i := fun i hi => by
    have := allC_spec h3 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2
  have hAz : Pr.Az X j k = X.az j k ((List.range Pr.N).map fun i =>
      ((TzAll Pr X).getD i []).getD (Pr.v j k i) []) (CzF Pr Y j k) := by
    rw [Prof.Az, hCz']
    congr 1
    exact List.map_congr_left fun i hi => by
      rw [TzAll_getD (List.mem_range.mp hi) (hv i (List.mem_range.mp hi))]
  have hXz : ∀ i ≤ Pr.N, (xzL Pr (TzAll Pr X) j k Pr.N 0 (X.az j k ((List.range Pr.N).map fun i =>
      ((TzAll Pr X).getD i []).getD (Pr.v j k i) []) (CzF Pr Y j k))).getD i []
        = Pr.Xz X j k i := by
    intro i hi
    have key := xzL_getD (X := X) hv i Pr.N 0 hi (by omega)
    rw [Nat.zero_add] at key
    rw [← key, ← hAz]
    rfl
  simp only [Prof.chkK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, allC_of fun i hi => ?_⟩, allC_of fun t ht => ?_⟩
  · rw [← hXz Pr.N le_rfl, hCz']
    exact h1
  · rw [hAz]
    exact h2
  · have hi3 := allC_spec h3 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi3 ⊢
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hi3
    refine ⟨⟨⟨⟨c1, c2⟩, c3⟩, ?_⟩, ?_⟩
    · rw [← hXz i hi.le]
      exact c4
    · exact kronOK_mono (mbnd_mono Pr.P _ (X.MT_nonneg _ _) (nXX_le hQB i) (Pr.MX_nonneg X j k i)
        (MX_le hQB i) (nXX_le hQB (i + 1)) (MX_le hQB (i + 1))) c5
  · have := allC_spec h4 t ht
    rw [redchk_eq, hAz]
    exact this

/-- **The original heavy check from the fast checks.** -/
theorem heavyI_of_fast {j : ℕ} (hA : partA Pr Y hF j = true) (hT : chkTall Pr X = true)
    (hK : chkKall Pr X Y j = true) : Pr.heavyI X j = true := by
  have hA' := hA
  simp only [partA, Bool.and_eq_true] at hA'
  obtain ⟨⟨⟨⟨hb, hl⟩, hs⟩, -⟩, -⟩ := hA'
  simp only [Prof.heavyI, Bool.and_eq_true]
  refine ⟨⟨⟨hb, chkA_of hF hA⟩, chkT_of hT⟩, allC_of fun k hk => ?_⟩
  have hc : ccC Pr Y j k = true := by
    simp only [ccC, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hb, hl⟩, hs⟩, Nat.le_of_lt_succ hk⟩
  exact chkK_of hF hc (allC_spec hK k hk)

end Sound

end Fast
end Elim
end Saari.EqualMass
