import Saari.EqualMassDimOne.TriangleElimMemChk
import Saari.EqualMassDimOne.TriangleElimDigit

/-!
# Equal-Mass, dimension one: the heavy checks of a profile with products of short numbers

The checks of `Saari.EqualMassDimOne.TriangleElimMemChk`, evaluated on component lists with the
products `Split.mZ`, and with shifts and masks in place of quotients by powers of two.  No product or
quotient of two very long numbers is formed.  `heavyI_of_split`: `Prof.heavyI X j` from `partS`,
`chkTallS` and `chkKS`.
-/

namespace Saari.EqualMass
namespace Elim
namespace Split
open RP ElimDet Cert Fast Mem

/-! ### Digits by shifts and masks -/

/-- `Cert.gs` as a sum of shifted ones. -/
def gsS (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gsS L n + 1 <<< (L * n)

lemma gsS_eq {L : ℕ} (hL : 0 < L) (n : ℕ) : gsS L n = gs L n := by
  rw [gs_eq_sum hL]
  induction n with
  | zero => rfl
  | succ n ih => rw [gsS, ih, Finset.sum_range_succ, Nat.shiftLeft_eq, one_mul]

/-- `Cert.ud` with mask `m = 2^L - 1`. -/
def udS (L m : ℕ) (o : ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, M => fcN n M fun M => (((M &&& m : ℕ) : ℤ) - o) :: udS L m o n (M >>> L)

lemma udS_eq (L : ℕ) (o : ℤ) : ∀ n M, udS L (2 ^ L - 1) o n M = ud L o n M
  | 0, _ => rfl
  | n + 1, M => by
    rw [udS, fcN_eq, ud, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, udS_eq L o n]

def dgS (L t n : ℕ) (N : ℤ) : List ℤ :=
  udS L (2 ^ L - 1) ((2 ^ (t - 1) : ℕ) : ℤ) n (N + ((gsS L n <<< (t - 1) : ℕ) : ℤ)).toNat

lemma dgS_eq {L : ℕ} (hL : 0 < L) (t n : ℕ) (N : ℤ) : dgS L t n N = dg L t n N := by
  rw [dgS, udS_eq, gsS_eq hL, Nat.shiftLeft_eq, Nat.mul_comm, dg]

/-- `Cert.mk` for a mask of `t` bits, written as a difference of shifted sums. -/
def mkS (L t n : ℕ) (N : ℤ) : Bool :=
  decide (0 ≤ N + ((gsS L n <<< (t - 1) : ℕ) : ℤ)) &&
    decide ((N + ((gsS L n <<< (t - 1) : ℕ) : ℤ)).toNat &&& (gsS L n <<< t - gsS L n) =
      (N + ((gsS L n <<< (t - 1) : ℕ) : ℤ)).toNat)

lemma mkS_eq {L : ℕ} (hL : 0 < L) (t n : ℕ) (N : ℤ) : mkS L t n N = mk L t n N := by
  have h1 : gs L n <<< (t - 1) = 2 ^ (t - 1) * gs L n := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have h2 : gs L n <<< t - gs L n = (2 ^ t - 1) * gs L n := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, Nat.mul_comm]
  rw [mkS, gsS_eq hL, h1, h2, mk]

section Defs
variable (Pr : Prof) (X : IX) (Y : FX)

/-! ### The packed resultant -/

/-- `resG2` on elements. -/
def r2 (Pn : List Sg) (two a b c b0 b1 b2 : List (List Sg)) :
    List (List Sg) :=
  fsh a fun a =>
  fsh b fun b =>
  fsh c fun c =>
  fsh b0 fun b0 =>
  fsh b1 fun b1 =>
  fsh b2 fun b2 =>
  fsh (rmulH Pn a c) fun ac =>
  fsh (rmulH Pn two ac) fun d =>
  fsh (rmulH Pn b b) fun bb =>
  fsh (lsubH bb d) fun P2 =>
  fsh (rmulH Pn a a) fun aa =>
  fsh (rmulH Pn aa b0) fun y =>
  fsh (rmulH Pn a b) fun ab =>
  fsh (rmulH Pn ab b1) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn P2 b2) fun z =>
  fsh (laddH y z) fun y =>
  fsh (rmulH Pn b0 y) fun s =>
  fsh (rmulH Pn a b1) fun y =>
  fsh (rmulH Pn b b2) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn c y) fun y =>
  fsh (rmulH Pn b1 y) fun y =>
  fsh (laddH s y) fun s =>
  fsh (rmulH Pn c c) fun y =>
  fsh (rmulH Pn y b2) fun y =>
  fsh (rmulH Pn b2 y) fun y =>
  laddH s y

/-- `resG4` on elements. -/
def r4 (Pn : List Sg) (two a b c b0 b1 b2 b3 b4 : List (List Sg)) :
    List (List Sg) :=
  fsh a fun a =>
  fsh b fun b =>
  fsh c fun c =>
  fsh b0 fun b0 =>
  fsh b1 fun b1 =>
  fsh b2 fun b2 =>
  fsh b3 fun b3 =>
  fsh b4 fun b4 =>
  fsh (rmulH Pn a c) fun ac =>
  fsh (rmulH Pn two ac) fun d =>
  fsh (rmulH Pn b b) fun bb =>
  fsh (lsubH bb d) fun P2 =>
  fsh (lsubH P2 ac) fun y =>
  fsh (rmulH Pn b y) fun Q3 =>
  fsh (rmulH Pn b Q3) fun y =>
  fsh (rmulH Pn ac P2) fun z =>
  fsh (lsubH y z) fun P4 =>
  fsh (rmulH Pn a a) fun a2 =>
  fsh (rmulH Pn a2 a) fun a3 =>
  fsh (rmulH Pn c c) fun c2 =>
  fsh (rmulH Pn a2 a2) fun y =>
  fsh (rmulH Pn y b0) fun y =>
  fsh (rmulH Pn a3 b) fun z =>
  fsh (rmulH Pn z b1) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn a2 P2) fun z =>
  fsh (rmulH Pn z b2) fun z =>
  fsh (laddH y z) fun y =>
  fsh (rmulH Pn a Q3) fun z =>
  fsh (rmulH Pn z b3) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn P4 b4) fun z =>
  fsh (laddH y z) fun y =>
  fsh (rmulH Pn b0 y) fun s =>
  fsh (rmulH Pn a3 b1) fun y =>
  fsh (rmulH Pn a2 b) fun z =>
  fsh (rmulH Pn z b2) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn a P2) fun z =>
  fsh (rmulH Pn z b3) fun z =>
  fsh (laddH y z) fun y =>
  fsh (rmulH Pn Q3 b4) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn c y) fun y =>
  fsh (rmulH Pn b1 y) fun y =>
  fsh (laddH s y) fun s =>
  fsh (rmulH Pn a2 b2) fun y =>
  fsh (rmulH Pn a b) fun z =>
  fsh (rmulH Pn z b3) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn P2 b4) fun z =>
  fsh (laddH y z) fun y =>
  fsh (rmulH Pn c2 y) fun y =>
  fsh (rmulH Pn b2 y) fun y =>
  fsh (laddH s y) fun s =>
  fsh (rmulH Pn a b3) fun y =>
  fsh (rmulH Pn b b4) fun z =>
  fsh (lsubH y z) fun y =>
  fsh (rmulH Pn c2 c) fun z =>
  fsh (rmulH Pn z y) fun y =>
  fsh (rmulH Pn b3 y) fun y =>
  fsh (laddH s y) fun s =>
  fsh (rmulH Pn c2 c2) fun y =>
  fsh (rmulH Pn y b4) fun y =>
  fsh (rmulH Pn b4 y) fun y =>
  laddH s y

/-- The leaf `Fast.fsL` as an element. -/
def lfH (m i : ℕ) : List (List Sg) :=
  if leafC Pr Y m i = true then
    (Y.pl m).2.map fun rows => (rows.getD i []).map fun r => Sg.ofZ (rowZ (Y.pl m).1 Pr.L r)
  else []

lemma vl_ofZ (B : ℤ) : ∀ l : List ℤ, vl B (l.map Sg.ofZ) = evalListInt B l
  | [] => rfl
  | c :: cs => by rw [List.map_cons, vl_cons, vl_ofZ B cs, Sg.val_ofZ, evalListInt]

lemma Vh_lfH (m i : ℕ) : Vh ((2 ^ (Pr.L * Pr.D) : ℕ) : ℤ) (lfH Pr Y m i) = (fsL Pr Y m i).z := by
  unfold lfH fsL fsLeaf
  by_cases h : leafC Pr Y m i = true
  · have h' := h
    unfold leafC at h'
    rw [ite_eq_left h, dite_eq_left h']
    show _ = fsZ Pr.L Pr.D (Y.pl m) i
    simp only [Vh, fsZ, List.map_map]
    refine List.map_congr_left fun rows _ => ?_
    simp only [Function.comp_apply]
    rw [← vl_ofZ, List.map_map]
    rfl
  · have h' := h
    unfold leafC at h'
    rw [ite_eq_right h, dite_eq_right h']
    rfl

/-- The packed resultant `Fast.VF`, as an element. -/
def VH (j : ℕ) : List (List Sg) :=
  if j = 3 then
    r2 (ngP Pr.P) (sg1 (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z) (lfH Pr Y 2 2)
      (lfH Pr Y 2 1) (lfH Pr Y 2 0) (lfH Pr Y 3 0) (lfH Pr Y 3 1) (lfH Pr Y 3 2)
  else
    r4 (ngP Pr.P) (sg1 (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z) (lfH Pr Y 2 2)
      (lfH Pr Y 2 1) (lfH Pr Y 2 0) (lfH Pr Y j 0) (lfH Pr Y j 1) (lfH Pr Y j 2)
      (lfH Pr Y j 3) (lfH Pr Y j 4)

/-- The packed resultant `Fast.VF`. -/
def VS (j : ℕ) : List ℤ := (VH Pr Y j).map (vlZ (Pr.L * Pr.D))

theorem VS_eq (j : ℕ) : VS Pr Y j = VF Pr Y j := by
  have h : VS Pr Y j = Vh ((2 ^ (Pr.L * Pr.D) : ℕ) : ℤ) (VH Pr Y j) :=
    List.map_congr_left fun l _ => vlZ_eq _ l
  rw [h]
  unfold VH VF resEA
  split_ifs
  · simp only [r2, fsh_eq, Vh_rmulH, Vh_laddH, Vh_lsubH, Vh_lfH, Vh_sg1]; rfl
  · simp only [r4, fsh_eq, Vh_rmulH, Vh_laddH, Vh_lsubH, Vh_lfH, Vh_sg1]; rfl

/-! ### The resultant and its slices -/

/-- `h`-slices of the packed resultant `V`, one list per `α`-component. -/
def slS (V : List ℤ) (j : ℕ) : List (List ℤ) :=
  V.map (dgS (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1))

/-- `Mem.CzV` from the slices. -/
def CzS (sl : List (List ℤ)) (k : ℕ) : List ℤ := sl.map fun l => l.getD k 0

lemma CzS_eq (h : 0 < Pr.L * Pr.D) (V : List ℤ) (j k : ℕ) :
    CzS (slS Pr V j) k = CzV Pr V j k := by
  have e : dgS (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1) =
      dg (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1) := funext fun N => dgS_eq h _ _ N
  rw [CzS, slS, CzV, e]

/-- `Mem.sliceV`. -/
def sliceS (V : List ℤ) (j : ℕ) : Bool :=
  decide (1 < Pr.L * Pr.D) &&
  V.all (mkS (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1)) &&
  allC (fun k => decide (0 < Y.tC j k) && decide (Y.tC j k < Pr.L) &&
    mks Pr.L (Y.tC j k) (Pr.lenC j k) (CzS (slS Pr V j) k)) (Pr.dh j + 1)

/-- `Mem.xaZ`, with the products by the packed literals `h^k` as shifts. -/
def xaS (V : List ℤ) (j : ℕ) : List ℤ :=
  lsub V (sumG [] ladd ((List.range (Pr.dh j + 1)).map fun k =>
    (CzS (slS Pr V j) k).map fun c => shZ c (Pr.L * Pr.D * k)))

/-- `Mem.partV`. -/
def partVS (V : List ℤ) (j : ℕ) : Bool :=
  Pr.baseOK && leafOK Pr Y j && sliceS Pr Y V j && sumOK Pr j &&
    (decide (1 ≤ Pr.P.length) && decide (0 < Pr.D) && decide (0 < Pr.H) &&
      kronOK Pr.L Pr.D Pr.H (xaB Pr Y j) && hxOK Pr j &&
      (xaS Pr V j).all (fun z => decide (z = 0)))

lemma evalListInt_pow (B : ℤ) : ∀ k, evalListInt B (List.replicate k 0 ++ [1]) = B ^ k
  | 0 => by simp [evalListInt]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, evalListInt, evalListInt_pow B k]; ring

lemma litQ_hPow : ∀ k, litQ (hPow k) = 1
  | 0 => rfl
  | k + 1 => by
    have h := litQ_hPow k
    simp only [litQ, hPow, fmax, List.map_cons, List.map_nil, List.map_append, List.foldr_cons,
      List.foldr_nil, List.replicate_succ, List.cons_append, List.length_nil, Nat.zero_max] at h ⊢
    exact h

lemma hx_eq (h1 : 1 ≤ Pr.P.length) (hD : 0 < Pr.D) (k : ℕ) :
    hx Pr k = ((2 ^ (Pr.L * Pr.D * k) : ℕ) : ℤ) := by
  have hc : (decide ((hPow k).length ≤ Pr.P.length) && decide (litQ (hPow k) ≤ Pr.D)) = true := by
    rw [litQ_hPow, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨h1, hD⟩
  have hz : (slowLeaf (hPow k) : EA Pr.P Pr.L Pr.D Pr.H).z = litZ Pr.L Pr.D Pr.H (hPow k) := by
    unfold slowLeaf; rw [dite_eq_left hc]; rfl
  have e := evalListInt_pow ((2 ^ (Pr.L * Pr.D) : ℕ) : ℤ) k
  rw [hx, hz, pow_mul, Nat.cast_pow, ← e]
  simp [litZ, hPow, evalList3, evalListInt2, evalListInt]

lemma xaS_eq (h : 0 < Pr.L * Pr.D) (h1 : 1 ≤ Pr.P.length) (hD : 0 < Pr.D) (V : List ℤ) (j : ℕ) :
    xaS Pr V j = xaZ Pr V j := by
  simp only [xaS, xaZ, CzS_eq Pr h, hx_eq Pr h1 hD, shZ_eq]

lemma partV_of_split (h : 0 < Pr.L * Pr.D) {V : List ℤ} {j : ℕ} (hV : partVS Pr Y V j = true) :
    partV Pr Y V j = true := by
  have e : mkS (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1) =
      mk (Pr.L * Pr.D) (Pr.L * Pr.D - 1) (Pr.dh j + 1) := funext fun N => mkS_eq h _ _ N
  have hV' := hV
  simp only [partVS, Bool.and_eq_true, decide_eq_true_eq] at hV'
  obtain ⟨-, ⟨⟨⟨⟨h1, hD⟩, -⟩, -⟩, -⟩, -⟩ := hV'
  simp only [partVS, sliceS, xaS_eq Pr h h1 hD, CzS_eq Pr h, e] at hV
  simpa only [partV, sliceV, chkAV] using hV

/-! ### Power tables and coefficient certificates -/

/-- `Fast.TzTab`. -/
def TzTabS (i : ℕ) : List (List ℤ) :=
  iterI (fun _ t => rmulF Pr.P (Pr.Sz i) t) (X.eT i + 1) 0 [1]

def TzAllS : List (List (List ℤ)) := (List.range Pr.N).map (TzTabS Pr X)

lemma TzAllS_eq : TzAllS Pr X = TzAll Pr X := by
  unfold TzAllS TzAll
  refine List.map_congr_left fun i _ => ?_
  unfold TzTabS TzTab
  congr 1
  funext e t
  rw [rmulF_eq, Pk.rmulC_eq]

/-- `Fast.chkTall`. -/
def chkTallS : Bool := allC (fun i => chkTF Pr X (TzAllS Pr X) i) Pr.N

theorem chkTallS_eq : chkTallS Pr X = chkTall Pr X := by rw [chkTallS, TzAllS_eq]; rfl

/-- `Fast.xzL`. -/
def xzS (T : List (List (List ℤ))) (j k : ℕ) : ℕ → ℕ → List ℤ → List (List ℤ)
  | 0, _, x => [x]
  | n + 1, i, x => x :: xzS T j k n (i + 1) (rmulF Pr.P
      ((T.getD i []).getD (Pr.v j k i) []) x)

lemma xzS_eq (T : List (List (List ℤ))) (j k : ℕ) : ∀ (n i : ℕ) (x : List ℤ),
    xzS Pr T j k n i x = xzL Pr T j k n i x
  | 0, _, _ => rfl
  | n + 1, i, x => by rw [xzS, xzL, rmulF_eq, Pk.rmulC_eq, xzS_eq T j k n]

/-- `Mem.chkK0`, the packed coefficient `cz` and the witness evaluated once. -/
def chkKS (T : List (List (List ℤ))) (j k : ℕ) (cz : List ℤ) : Bool :=
  fcl (32 * k + 2 ^ 22) cz fun cz =>
  fcl (32 * k + 2 ^ 23) (X.az j k ((List.range Pr.N).map fun i => (T.getD i []).getD (Pr.v j k i) []) cz) fun az =>
  let xl := xzS Pr T j k Pr.N 0 az
  decide (xl.getD Pr.N [] = cz) && decide (az.length ≤ Pr.P.length) &&
  allC (fun i =>
    decide (0 < X.tX j k i) && decide (X.tX j k i ≤ Pr.L) && decide (Pr.v j k i ≤ X.eT i) &&
    mks Pr.L (X.tX j k i) (Pr.nX j k i) (xl.getD i []) &&
    kronOK Pr.L Pr.D 1 (mbnd Pr.P (Pr.v j k i * Pr.dS i + 1) (X.MT i (Pr.v j k i))
      (nXF Pr j k i) (MXF Pr X Y j k i) (nXF Pr j k (i + 1)) (MXF Pr X Y j k (i + 1)))) Pr.N &&
  allC (fun t => redchkD Pr X j k t az) Pr.roots.length

lemma chkKS_eq (T : List (List (List ℤ))) (j k : ℕ) (cz : List ℤ) :
    chkKS Pr X Y T j k cz = chkK0 Pr X Y T j k cz := by
  unfold chkKS chkK0
  simp only [fcl_eq, xzS_eq, redchkD_eq]

/-- The resultant part of the heavy check. -/
def partS (V : List ℤ) (j : ℕ) : Bool :=
  decide (0 < Pr.L * Pr.D) &&
  fcl (2 ^ 24) V fun V => Nat.beq V.length Pr.P.length && partVS Pr Y V j

/-- The coefficient certificates `lo ≤ k < lo + n` of `G_j`. -/
def partK (V : List ℤ) (j lo n : ℕ) : Bool :=
  fcl (2 ^ 24) V fun V =>
    allC (fun i => chkKS Pr X Y (TzAllS Pr X) j (lo + i) (CzS (slS Pr V j) (lo + i))) n

end Defs

section Sound
variable {Pr : Prof} {X : IX} {Y : FX}

theorem partK_spec {V : List ℤ} {j lo n : ℕ} (hV : V = VF Pr Y j) (h0 : 0 < Pr.L * Pr.D)
    (h : partK Pr X Y V j lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → chkK0 Pr X Y (TzAll Pr X) j k (CzV Pr (VF Pr Y j) j k) = true := by
  intro k h1 h2
  rw [partK, fcl_eq, hV] at h
  have := allC_spec h (k - lo) (by omega)
  rwa [show lo + (k - lo) = k by omega, chkKS_eq, TzAllS_eq, CzS_eq Pr h0] at this

/-- **The original heavy check from the checks with products of short numbers.** -/
theorem heavyI_of_split (hF : ∀ m, Pr.F m = unpackLitE (Y.pl m)) {V : List ℤ} {j : ℕ}
    (hV' : V = VF Pr Y j) (hA : partS Pr Y V j = true) (hT : chkTallS Pr X = true)
    (hK : ∀ k < Pr.dh j + 1,
      chkK0 Pr X Y (TzAll Pr X) j k (CzV Pr (VF Pr Y j) j k) = true) :
    Pr.heavyI X j = true := by
  rw [partS, fcl_eq, hV', Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨h0, hlen, hV⟩ := hA
  replace hV := partV_of_split Pr Y h0 hV
  rw [chkTallS_eq] at hT
  exact heavyI_of_fast hF (partA_of hF (Nat.eq_of_beq_eq_true hlen) hV) hT
    (allC_of fun k hk => hK k hk)

end Sound

end Split
end Elim
end Saari.EqualMass
