import Saari.EqualMassDimOne.TriangleElimMemRes

/-!
# Equal-Mass, dimension one: the heavy checks of a profile with a supplied packed resultant

The fast checks of `Saari.EqualMassDimOne.TriangleElimIndepFastProf` with the packed resultant as an
argument `V`, so that the kernel evaluates it by `Mem.VN` (one natural number per element) and
never forms `Fast.VF`.  The coefficient certificates are split into ranges of `k`
(`memK j lo n`), so that one resultant can be checked by several declarations.

`heavyI_of_mem`: `Prof.heavyI X j` from `memA`, `Fast.chkTall` and `memK` on ranges covering
`0, …, dh j`.
-/

namespace Saari.EqualMass
namespace Elim
namespace Mem
open RP ElimDet Cert Fast Pk

/-- Mirror of `Fast.sumL` on one field. -/
def sumG {α : Type} (z : α) (add : α → α → α) : List α → α
  | [] => z
  | [a] => a
  | a :: b :: l => add a (sumG z add (b :: l))

lemma sumL_z {P : List ℤ} {L D H : ℕ} : ∀ l : List (EA P L D H),
    (sumL l).z = sumG [] ladd (l.map fun a => a.z)
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show ladd a.z (sumL (b :: l)).z = _
    rw [sumL_z (b :: l)]
    rfl

lemma sumL_b {P : List ℤ} {L D H : ℕ} : ∀ l : List (EA P L D H),
    (sumL l).b = sumG (litBnd D []) Bnd.join (l.map fun a => a.b)
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    show a.b.join (sumL (b :: l)).b = _
    rw [sumL_b (b :: l)]
    rfl

/-! ### Products with a single entry -/

lemma map_neg_mul_zero (P : List ℤ) : P.map (fun p => -p * (0 : ℤ)) = List.replicate P.length 0 := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [List.replicate_succ]

lemma ladd_zeros : ∀ (l : List ℤ) (n : ℕ), n ≤ l.length → ladd l (List.replicate n 0) = l
  | [], n, h => by
    have : n = 0 := by simpa using h
    subst this; rfl
  | x :: xs, 0, _ => by simp [ladd]
  | x :: xs, n + 1, h => by
    simp only [List.replicate_succ, ladd, add_zero]
    rw [ladd_zeros xs n (by simpa using h)]

lemma shiftRed_nil (P : List ℤ) (hd : 1 ≤ P.length) :
    shiftRed P [] = List.replicate P.length 0 := by
  unfold shiftRed
  simp only [List.take_nil, List.getD_nil, map_neg_mul_zero]
  obtain ⟨d, hd'⟩ : ∃ d, P.length = d + 1 := ⟨P.length - 1, by omega⟩
  rw [hd', List.replicate_succ]
  simp [ladd]

lemma shiftRed_pad (P u : List ℤ) (n : ℕ) (h : u.length + (n + 1) = P.length) :
    shiftRed P (u ++ List.replicate (n + 1) 0) = 0 :: (u ++ List.replicate n 0) := by
  unfold shiftRed
  have h1 : (u ++ List.replicate (n + 1) (0 : ℤ)).getD (P.length - 1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_replicate]
    split_ifs <;> rfl
  have h2 : (u ++ List.replicate (n + 1) (0 : ℤ)).take (P.length - 1) =
      u ++ List.replicate n 0 := by
    rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate]
    congr 2
    omega
  rw [h1, h2, map_neg_mul_zero]
  exact ladd_zeros _ _ (by simp; omega)

lemma rmul_pad (P : List ℤ) (hd : 1 ≤ P.length) (x : ℤ) : ∀ (cs : List ℤ) (n : ℕ), cs ≠ [] →
    cs.length + n = P.length →
    rmul P cs [x] = cs.map (fun c => c * x) ++ List.replicate n 0
  | [], _, h, _ => absurd rfl h
  | [c], n, _, h => by
    show ladd (lsmul c [x]) (shiftRed P []) = _
    rw [shiftRed_nil P hd, ← h]
    rw [List.length_singleton, Nat.add_comm, List.replicate_succ]
    simp [lsmul, ladd]
  | c :: c' :: cs, n, _, h => by
    show ladd (lsmul c [x]) (shiftRed P (rmul P (c' :: cs) [x])) = _
    rw [rmul_pad P hd x (c' :: cs) (n + 1) (by simp) (by simp at h ⊢; omega),
      shiftRed_pad P _ n (by simp at h ⊢; omega)]
    simp [lsmul, ladd]

lemma rmul_single (P : List ℤ) (hd : 1 ≤ P.length) (x : ℤ) (cs : List ℤ)
    (h : cs.length = P.length) : rmul P cs [x] = cs.map (fun c => c * x) := by
  have hne : cs ≠ [] := by rintro rfl; simp at h; omega
  rw [rmul_pad P hd x cs 0 hne (by omega)]
  simp

lemma eq_singleton_of_length {l : List ℤ} (h : l.length = 1) : l = [l.getD 0 0] := by
  match l, h with
  | [a], _ => rfl

/-! ### Evaluation of a digit list by pairing -/

/-- Combine adjacent digits. -/
def pairI (B : ℤ) : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: l => (x + B * y) :: pairI B l

lemma evalListInt_pairI (B : ℤ) : ∀ l, evalListInt (B * B) (pairI B l) = evalListInt B l
  | [] => rfl
  | [x] => by simp [pairI, evalListInt]
  | x :: y :: l => by
    rw [pairI, evalListInt, evalListInt_pairI B l, evalListInt, evalListInt]
    ring

/-- `evalListInt` by repeated pairing (`f` rounds). -/
def evD : ℕ → ℤ → List ℤ → ℤ
  | 0, B, l => evalListInt B l
  | _ + 1, _, [] => 0
  | _ + 1, _, [x] => x
  | f + 1, B, x :: y :: l => evD f (B * B) (pairI B (x :: y :: l))

lemma evD_eq : ∀ (f : ℕ) (B : ℤ) (l : List ℤ), evD f B l = evalListInt B l
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, [x] => by simp [evD, evalListInt]
  | f + 1, B, x :: y :: l => by rw [evD, evD_eq f, evalListInt_pairI]

/-! ### Packed literals with distinguishable rows -/

/-- The same packed literal, each row written as `x + n * 0` with a distinct `n`: the kernel then
tells the lazy terms of different rows apart without comparing the big numbers. -/
def saltL (pl : PLitE) : PLitE :=
  (pl.1, pl.2.zipIdx.map fun a => a.1.zipIdx.map fun b => b.1.zipIdx.map fun p =>
    (p.1.1, p.1.2 + ((a.2 * 64 + b.2) * 64 + p.2) * 0))

lemma saltL_eq (pl : PLitE) : saltL pl = pl := by
  obtain ⟨wd, l⟩ := pl
  simp only [saltL, Nat.mul_zero, Nat.add_zero, Prod.mk.eta]
  have e : ∀ {α : Type} (l : List α), (l.zipIdx.map fun p => p.1) = l :=
    fun l => List.zipIdx_map_fst _ l
  simp only [e]

section Defs
variable (Pr : Prof) (X : IX) (Y : FX) (Q : MP)

/-- Packed coefficient of `h^k` from the packed resultant `V`. -/
def CzV (V : List ℤ) (j k : ℕ) : List ℤ :=
  (V.map (dg (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1))).map fun sl => sl.getD k 0

/-- `Fast.sliceChk` on `V`. -/
def sliceV (V : List ℤ) (j : ℕ) : Bool :=
  decide (1 < Pr.L * Pr.D) &&
  V.all (mk (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1)) &&
  allC (fun k => decide (0 < Y.tC j k) && decide (Y.tC j k < Pr.L) &&
    mks Pr.L (Y.tC j k) (Pr.lenC j k) (CzV Pr V j k)) (Pr.dh j + 1)

/-- The packed value of the literal `h^k` (a single entry). -/
def hx (k : ℕ) : ℤ := (slowLeaf (hPow k) : EA Pr.P Pr.L Pr.D Pr.H).z.getD 0 0

/-- The packed literals `h^k` have a single entry. -/
def hxOK (j : ℕ) : Bool :=
  allC (fun k => Nat.beq (slowLeaf (hPow k) : EA Pr.P Pr.L Pr.D Pr.H).z.length 1) (Pr.dh j + 1)

/-- Packed value of `Fast.XA` on `V` (products with `h^k` entrywise). -/
def xaZ (V : List ℤ) (j : ℕ) : List ℤ :=
  lsub V (sumG [] ladd ((List.range (Pr.dh j + 1)).map fun k =>
    (CzV Pr V j k).map fun c => c * hx Pr k))

/-- Bound of `Fast.XA`. -/
def xaB (j : ℕ) : Bnd :=
  (resEA Pr Y j).b.join (sumG (litBnd Pr.D []) Bnd.join ((List.range (Pr.dh j + 1)).map fun k =>
    mulB (1 + pmax Pr.P) Pr.P.length
      ((⟨Pr.lenC j k, Pr.lenC j k, 1, ((2 ^ (Y.tC j k - 1) : ℕ) : ℤ)⟩ : Bnd).prod
        (slowLeaf (hPow k) : EA Pr.P Pr.L Pr.D Pr.H).b)))

/-- `Fast.chkAF` on `V`. -/
def chkAV (V : List ℤ) (j : ℕ) : Bool :=
  decide (1 ≤ Pr.P.length) && decide (0 < Pr.D) && decide (0 < Pr.H) &&
    kronOK Pr.L Pr.D Pr.H (xaB Pr Y j) && hxOK Pr j &&
    (xaZ Pr V j).all (fun z => decide (z = 0))

/-- `Fast.partA` on `V`. -/
def partV (V : List ℤ) (j : ℕ) : Bool :=
  Pr.baseOK && leafOK Pr Y j && sliceV Pr Y V j && sumOK Pr j && chkAV Pr Y V j

/-- `Fast.chkKF` with the packed coefficient as an argument. -/
def chkK0 (T : List (List (List ℤ))) (j k : ℕ) (cz : List ℤ) : Bool :=
  let az := X.az j k ((List.range Pr.N).map fun i => (T.getD i []).getD (Pr.v j k i) []) cz
  let xl := xzL Pr T j k Pr.N 0 az
  decide (xl.getD Pr.N [] = cz) && decide (az.length ≤ Pr.P.length) &&
  allC (fun i =>
    decide (0 < X.tX j k i) && decide (X.tX j k i ≤ Pr.L) && decide (Pr.v j k i ≤ X.eT i) &&
    mks Pr.L (X.tX j k i) (Pr.nX j k i) (xl.getD i []) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (Pr.v j k i * Pr.dS i + 1) (X.MT i (Pr.v j k i))
      (nXF Pr j k i) (MXF Pr X Y j k i) (nXF Pr j k (i + 1)) (MXF Pr X Y j k (i + 1)))) Pr.N &&
  allC (fun t => redchkF Pr X j k t az) Pr.roots.length

/-- `Fast.TzTab` with products by `rmulK`. -/
def TzTabK (w i : ℕ) : List (List ℤ) :=
  iterI (fun e t => rmulK Pr.P w (Pr.L * (Pr.dS i + 1)) (Pr.L * (e * Pr.dS i + 1)) (Pr.Sz i) t)
    (X.eT i + 1) 0 [1]

def TzAllK (w : ℕ) : List (List (List ℤ)) := (List.range Pr.N).map (TzTabK Pr X w)

/-- `Fast.chkTall` on the tables `TzAllK`. -/
def chkTallK (w : ℕ) : Bool := allC (fun i => chkTF Pr X (TzAllK Pr X w) i) Pr.N

/-- `Fast.xzL` with products by `rmulK`. -/
def xzLK (w : ℕ) (T : List (List (List ℤ))) (j k : ℕ) : ℕ → ℕ → List ℤ → List (List ℤ)
  | 0, _, x => [x]
  | n + 1, i, x => x :: xzLK w T j k n (i + 1)
      (rmulK Pr.P w (Pr.L * (Pr.v j k i * Pr.dS i + 1)) (Pr.L * Pr.nX j k i)
        ((T.getD i []).getD (Pr.v j k i) []) x)

/-- `Fast.redchkF` with the reduced coefficient evaluated by pairing. -/
def redchkD (j k t : ℕ) (az : List ℤ) : Bool :=
  decide ((lev (Pr.roots.getD t 0) az -
    evD 12 (Bq Pr.L) (Pr.abar j t k)) % (Pr.p : ℤ) = 0) &&
  Cert.mk Pr.L X.tW (Pr.lenA j k) ((lev (Pr.roots.getD t 0) az -
    evD 12 (Bq Pr.L) (Pr.abar j t k)) / (Pr.p : ℤ)) &&
  ((Pr.abar j t k).all fun c => decide (|c| ≤ (Pr.p : ℤ))) &&
  decide (0 < X.tW) && decide (X.tW ≤ Pr.L) &&
  decide (2 * (hornM |Pr.roots.getD t 0| ((2 ^ (X.tX j k 0 - 1) : ℕ) : ℤ) az.length +
    ((Pr.p : ℤ) + (Pr.p : ℤ) * ((2 ^ (X.tW - 1) : ℕ) : ℤ))) < Bq Pr.L)

/-- `chkK0` with products by `rmulK`, `redchkD` and a supplied witness function `A`. -/
def chkKc (A : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ) (w : ℕ) (T : List (List (List ℤ)))
    (j k : ℕ) (cz : List ℤ) : Bool :=
  let az := A j k ((List.range Pr.N).map fun i => (T.getD i []).getD (Pr.v j k i) []) cz
  let xl := xzLK Pr w T j k Pr.N 0 az
  decide (xl.getD Pr.N [] = cz) && decide (az.length ≤ Pr.P.length) &&
  allC (fun i =>
    decide (0 < X.tX j k i) && decide (X.tX j k i ≤ Pr.L) && decide (Pr.v j k i ≤ X.eT i) &&
    mks Pr.L (X.tX j k i) (Pr.nX j k i) (xl.getD i []) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (Pr.v j k i * Pr.dS i + 1) (X.MT i (Pr.v j k i))
      (nXF Pr j k i) (MXF Pr X Y j k i) (nXF Pr j k (i + 1)) (MXF Pr X Y j k (i + 1)))) Pr.N &&
  allC (fun t => redchkD Pr X j k t az) Pr.roots.length

/-- The resultant part of the heavy check, evaluated on natural numbers. -/
def memA (j : ℕ) : Bool := vnOK Pr Y Q j && partV Pr Y (VN Pr Y Q j) j

/-- The coefficient certificates `lo ≤ k < lo + n` of `G_j`, evaluated on natural numbers, with
the witness function `A`. -/
def memK (A : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ) (j lo n : ℕ) : Bool :=
  allC (fun i => chkKc Pr X Y A Q.w (TzAllK Pr X Q.w) j (lo + i)
    (CzV Pr (VN Pr Y Q j) j (lo + i))) n

end Defs

section Sound
variable {Pr : Prof} {X : IX} {Y : FX} {Q : MP} (hF : ∀ m, Pr.F m = unpackLitE (Y.pl m))

lemma XA_z {j : ℕ} (hc : ∀ k < Pr.dh j + 1, ccC Pr Y j k = true) (hd : 1 ≤ Pr.P.length)
    (hlen : (VF Pr Y j).length = Pr.P.length) (hh : hxOK Pr j = true) :
    (XA Pr Y hF j).z = xaZ Pr (VF Pr Y j) j := by
  show lsub (resEA Pr Y j).z (sumL _).z = _
  rw [sumL_z, List.map_map]
  unfold xaZ
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have h := hc k (List.mem_range.mp hk)
  have h1 := Nat.eq_of_beq_eq_true (allC_spec hh k (List.mem_range.mp hk))
  show rmul Pr.P (ccLeaf Pr Y hF j k).z _ = _
  have e : (ccLeaf Pr Y hF j k).z = CzV Pr (VF Pr Y j) j k := by
    unfold ccLeaf
    split
    · rfl
    · contradiction
  rw [e, eq_singleton_of_length h1]
  exact rmul_single Pr.P hd _ _ (by simp [CzV, hlen])

lemma XA_b {j : ℕ} (hc : ∀ k < Pr.dh j + 1, ccC Pr Y j k = true) :
    (XA Pr Y hF j).b = xaB Pr Y j := by
  show (resEA Pr Y j).b.join (sumL _).b = _
  rw [sumL_b, List.map_map]
  unfold xaB
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have h := hc k (List.mem_range.mp hk)
  show mulB _ _ ((ccLeaf Pr Y hF j k).b.prod _) = _
  unfold ccLeaf
  split
  · rfl
  · contradiction

theorem partA_of {j : ℕ} (hlen : (VF Pr Y j).length = Pr.P.length)
    (h : partV Pr Y (VF Pr Y j) j = true) : partA Pr Y hF j = true := by
  simp only [partV, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hl⟩, hs⟩, hp⟩, hA⟩ := h
  have hs' : sliceChk Pr Y j = true := hs
  have hc : ∀ k < Pr.dh j + 1, ccC Pr Y j k = true := fun k hk => by
    simp only [ccC, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hb, hl⟩, hs'⟩, Nat.le_of_lt_succ hk⟩
  simp only [partA, Bool.and_eq_true]
  refine ⟨⟨⟨⟨hb, hl⟩, hs'⟩, hp⟩, ?_⟩
  simp only [chkAV, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hA
  simp only [chkAF, Bool.and_eq_true, decide_eq_true_eq]
  rw [XA_z hF hc h1 hlen h5, XA_b hF hc]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩

lemma TzAllK_eq (w : ℕ) : TzAllK Pr X w = TzAll Pr X := by
  unfold TzAllK TzAll
  refine List.map_congr_left fun i _ => ?_
  unfold TzTabK TzTab
  congr 1
  funext e t
  rw [rmulK_eq, Pk.rmulC_eq]

theorem chkTall_of {w : ℕ} (h : chkTallK Pr X w = true) : chkTall Pr X = true := by
  unfold chkTallK at h
  rw [TzAllK_eq] at h
  exact h

lemma xzLK_eq (w : ℕ) (T : List (List (List ℤ))) (j k : ℕ) : ∀ (n i : ℕ) (x : List ℤ),
    xzLK Pr w T j k n i x = xzL Pr T j k n i x
  | 0, _, _ => rfl
  | n + 1, i, x => by
    rw [xzLK, xzL, rmulK_eq, Pk.rmulC_eq, xzLK_eq w T j k n]

lemma redchkD_eq (j k t : ℕ) (az : List ℤ) : redchkD Pr X j k t az = redchkF Pr X j k t az := by
  unfold redchkD redchkF
  rw [evD_eq]

lemma chkKc_eq {A : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ}
    (hAz : ∀ j k ds cz, A j k ds cz = X.az j k ds cz) (w : ℕ) (T : List (List (List ℤ)))
    (j k : ℕ) (cz : List ℤ) : chkKc Pr X Y A w T j k cz = chkK0 Pr X Y T j k cz := by
  unfold chkKc chkK0
  simp only [hAz, xzLK_eq, redchkD_eq]

include hF in
/-- **The original heavy check from the checks on natural numbers.**  The ranges of the coefficient
certificates are supplied as a covering property. -/
theorem heavyI_of_mem {A : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ}
    (hAz : ∀ j k ds cz, A j k ds cz = X.az j k ds cz) {j : ℕ}
    (hA : memA Pr Y Q j = true) (hT : chkTall Pr X = true)
    (hK : ∀ k < Pr.dh j + 1,
      chkKc Pr X Y A Q.w (TzAllK Pr X Q.w) j k (CzV Pr (VN Pr Y Q j) j k) = true) :
    Pr.heavyI X j = true := by
  simp only [memA, Bool.and_eq_true] at hA
  obtain ⟨hv, hA⟩ := hA
  obtain ⟨hV, hlen⟩ := VF_spec hv
  rw [← hV] at hA
  refine heavyI_of_fast hF (partA_of hF hlen hA) hT (allC_of fun k hk => ?_)
  have := hK k hk
  rw [← hV, chkKc_eq hAz, TzAllK_eq] at this
  exact this

lemma memK_spec {A : ℕ → ℕ → List (List ℤ) → List ℤ → List ℤ} {j lo n : ℕ}
    (h : memK Pr X Y Q A j lo n = true) : ∀ k, lo ≤ k → k < lo + n →
    chkKc Pr X Y A Q.w (TzAllK Pr X Q.w) j k (CzV Pr (VN Pr Y Q j) j k) = true := by
  intro k h1 h2
  have := allC_spec h (k - lo) (by omega)
  rwa [show lo + (k - lo) = k by omega] at this

end Sound

end Mem
end Elim
end Saari.EqualMass
