import Saari.EqualMassDimOne.TriangleElimIndepProf

/-!
# Equal-Mass, dimension one: fast evaluation of the Kronecker zero tests

The checks `Elim.chk` spend almost all of their kernel time in list passes (`foldr max` bounds,
unpacking of literals, balanced digit lists).  This module provides the tools to evaluate the same
checks on packed integers only, with a proved link to the original definitions:

* `BLe`, `EA`: an expression tree together with its packed value and a *supplied* bound, both
  proved correct (`EA.hz`, `EA.hb`); generic formulas instantiated at `EA` compute the packed value
  and the bound and carry the proofs along (`chk_of_EA`);
* `fsLeaf`: the `w`-slice of a packed literal, evaluated by a linear loop on natural numbers
  (`litZ_wSlice`), with bounds read off the widths and counts of the packed rows;
* `bdZ_eval`, `bdZ_eq_dg`: the balanced digits of a packed integer are the canonical digits
  `Cert.dg` whenever the mask test `Cert.mk` holds with one bit to spare.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace Fast
open RP ElimDet Cert

/-! ## Order on bounds -/

/-- Componentwise order of bounds. -/
structure BLe (a b : Bnd) : Prop where
  dq : a.dq ≤ b.dq
  dv : a.dv ≤ b.dv
  dt : a.dt ≤ b.dt
  M : a.M ≤ b.M

lemma BLe.refl (a : Bnd) : BLe a a := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

lemma BLe.join {a a' b b' : Bnd} (h : BLe a a') (h' : BLe b b') : BLe (a.join b) (a'.join b') :=
  ⟨max_le_max h.dq h'.dq, max_le_max h.dv h'.dv, max_le_max h.dt h'.dt, add_le_add h.M h'.M⟩

lemma BLe.prod {a a' b b' : Bnd} (h : BLe a a') (h' : BLe b b') (ha : 0 ≤ a.M) (hb : 0 ≤ b.M) :
    BLe (a.prod b) (a'.prod b') := by
  refine ⟨Nat.add_le_add h.dq h'.dq, Nat.add_le_add h.dv h'.dv, Nat.add_le_add h.dt h'.dt, ?_⟩
  show (a.dt : ℤ) * (a.dv : ℤ) * a.M * b.M ≤ (a'.dt : ℤ) * (a'.dv : ℤ) * a'.M * b'.M
  have h1 : (a.dt : ℤ) ≤ a'.dt := by exact_mod_cast h.dt
  have h2 : (a.dv : ℤ) ≤ a'.dv := by exact_mod_cast h.dv
  have t0 : (0 : ℤ) ≤ a.dt := Int.natCast_nonneg _
  have v0 : (0 : ℤ) ≤ a.dv := Int.natCast_nonneg _
  have t0' : (0 : ℤ) ≤ a'.dt := Int.natCast_nonneg _
  have v0' : (0 : ℤ) ≤ a'.dv := Int.natCast_nonneg _
  have ha' : 0 ≤ a'.M := ha.trans h.M
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 v0 t0') h.M ha (mul_nonneg t0' v0')) h'.M hb
    (mul_nonneg (mul_nonneg t0' v0') ha')

lemma hornM_mono_M {c M M' : ℤ} (hc : 0 ≤ c) (h : M ≤ M') : ∀ n, hornM c M n ≤ hornM c M' n
  | 0 => le_rfl
  | n + 1 => add_le_add h (mul_le_mul_of_nonneg_left (hornM_mono_M hc h n) hc)

lemma BLe.mulB {c : ℤ} (hc : 0 ≤ c) (d : ℕ) {p p' : Bnd} (h : BLe p p') :
    BLe (mulB c d p) (mulB c d p') :=
  ⟨h.dq, h.dv, h.dt, hornM_mono_M hc h.M d⟩

lemma kronOK_mono {L D H : ℕ} {b b' : Bnd} (h : BLe b b') (hk : kronOK L D H b' = true) :
    kronOK L D H b = true := by
  simp only [kronOK, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
  have := h.M
  exact ⟨⟨h.dq.trans hk.1.1, h.dv.trans hk.1.2⟩, by linarith [hk.2]⟩

/-! ## Annotated expressions -/

/-- An expression with its packed value and a supplied bound. -/
structure EA (P : List ℤ) (L D H : ℕ) where
  e : E
  z : List ℤ
  b : Bnd
  hz : evZ P L D H e = z
  hok : ok P D e = true
  hb : BLe (bnd P D e) b
  hM : 0 ≤ (bnd P D e).M

namespace EA
variable {P : List ℤ} {L D H : ℕ}

protected def add (a b : EA P L D H) : EA P L D H where
  e := a.e + b.e
  z := ladd a.z b.z
  b := a.b.join b.b
  hz := by
    show ladd (evZ P L D H a.e) (evZ P L D H b.e) = _
    rw [a.hz, b.hz]
  hok := by
    show (ok P D a.e && ok P D b.e) = true
    rw [a.hok, b.hok]; rfl
  hb := a.hb.join b.hb
  hM := add_nonneg a.hM b.hM

protected def sub (a b : EA P L D H) : EA P L D H where
  e := a.e - b.e
  z := lsub a.z b.z
  b := a.b.join b.b
  hz := by
    show lsub (evZ P L D H a.e) (evZ P L D H b.e) = _
    rw [a.hz, b.hz]
  hok := by
    show (ok P D a.e && ok P D b.e) = true
    rw [a.hok, b.hok]; rfl
  hb := a.hb.join b.hb
  hM := add_nonneg a.hM b.hM

protected def mul (a b : EA P L D H) : EA P L D H where
  e := a.e * b.e
  z := rmul P a.z b.z
  b := mulB (1 + pmax P) P.length (a.b.prod b.b)
  hz := by
    show rmul P (evZ P L D H a.e) (evZ P L D H b.e) = _
    rw [a.hz, b.hz]
  hok := by
    show (ok P D a.e && ok P D b.e) = true
    rw [a.hok, b.hok]; rfl
  hb := BLe.mulB (by have := pmax_nonneg P; linarith) _ (a.hb.prod b.hb a.hM b.hM)
  hM := hornM_nonneg (by have := pmax_nonneg P; linarith) (prod_M_nonneg a.hM b.hM) _

instance : Add (EA P L D H) := ⟨EA.add⟩
instance : Sub (EA P L D H) := ⟨EA.sub⟩
instance : Mul (EA P L D H) := ⟨EA.mul⟩

@[simp] lemma add_e (a b : EA P L D H) : (a + b).e = a.e + b.e := rfl
@[simp] lemma sub_e (a b : EA P L D H) : (a - b).e = a.e - b.e := rfl
@[simp] lemma mul_e (a b : EA P L D H) : (a * b).e = a.e * b.e := rfl

lemma resG2_e (two a b c b0 b1 b2 : EA P L D H) :
    (resG2 two a b c b0 b1 b2).e = resG2 two.e a.e b.e c.e b0.e b1.e b2.e := rfl

lemma resG4_e (two a b c b0 b1 b2 b3 b4 : EA P L D H) :
    (resG4 two a b c b0 b1 b2 b3 b4).e = resG4 two.e a.e b.e c.e b0.e b1.e b2.e b3.e b4.e := rfl

end EA

/-- The original check follows from the check of the packed value against the supplied bound. -/
theorem chk_of_EA {P : List ℤ} {L D H : ℕ} (X : EA P L D H)
    (h : (decide (1 ≤ P.length) && decide (0 < D) && decide (0 < H) && kronOK L D H X.b &&
      X.z.all (fun z => decide (z = 0))) = true) : chk P L D H X.e = true := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [chk, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, X.hok⟩, kronOK_mono X.hb h4⟩, by rw [X.hz]; exact h5⟩

/-! ## Literal leaves -/

lemma litOK_of_le {D : ℕ} {a : Lit} (h : litQ a ≤ D) : litOK D a = true := by
  simp only [litOK, rowsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h, fun rows hrows => ⟨le_fmax _ _ (List.mem_map_of_mem hrows), fun r hr =>
    ⟨?_, fun row hrow => ⟨?_, fun c hc => ?_⟩⟩⟩⟩
  · exact (le_fmax _ _ (List.mem_map_of_mem hr)).trans
      (le_fmax _ _ (List.mem_map_of_mem (f := fun rows => fmax (rows.map List.length)) hrows))
  · exact ((le_fmax _ _ (List.mem_map_of_mem hrow)).trans
      (le_fmax _ _ (List.mem_map_of_mem (f := fun r => fmax (r.map List.length)) hr))).trans
      (le_fmax _ _ (List.mem_map_of_mem
        (f := fun rows => fmax (rows.map fun r => fmax (r.map List.length))) hrows))
  · exact (((le_zmax _ _ (List.mem_map_of_mem (f := fun c => |c|) hc)).trans
      (le_zmax _ _ (List.mem_map_of_mem (f := fun row => zmax (row.map fun c => |c|)) hrow))).trans
      (le_zmax _ _ (List.mem_map_of_mem
        (f := fun r => zmax (r.map fun row => zmax (row.map fun c => |c|))) hr))).trans
      (le_zmax _ _ (List.mem_map_of_mem
        (f := fun rows => zmax (rows.map fun r => zmax (r.map fun row =>
          zmax (row.map fun c => |c|)))) hrows))

section Leaves
variable {P : List ℤ} {L D H : ℕ}

/-- A literal leaf with supplied packed value and bound. -/
def litLeaf (a : Lit) (z : List ℤ) (b : Bnd) (hz : litZ L D H a = z)
    (hlen : a.length ≤ P.length) (hQ : litQ a ≤ D) (hb : BLe (litBnd D a) b) : EA P L D H where
  e := E.lit a
  z := z
  b := b
  hz := hz
  hok := by
    show (decide (a.length ≤ P.length) && litOK D a) = true
    rw [litOK_of_le hQ, Bool.and_true, decide_eq_true_eq]
    exact hlen
  hb := hb
  hM := zmax_nonneg _

/-- The zero leaf (`E.zero`). -/
def zeroLeaf : EA P L D H :=
  litLeaf [] [] (litBnd D []) rfl (Nat.zero_le _) (Nat.zero_le _) (BLe.refl _)

/-- A literal leaf evaluated by the original functions (for tiny literals). -/
def slowLeaf (a : Lit) : EA P L D H :=
  if h : (decide (a.length ≤ P.length) && decide (litQ a ≤ D)) = true then
    litLeaf a (litZ L D H a) (litBnd D a) rfl
      (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2) (BLe.refl _)
  else zeroLeaf

lemma slowLeaf_e {a : Lit} (h : (decide (a.length ≤ P.length) && decide (litQ a ≤ D)) = true) :
    (slowLeaf a : EA P L D H).e = E.lit a := by
  unfold slowLeaf
  split
  · rfl
  · contradiction

/-- A `q`-only leaf with supplied packed value and shape. -/
def qlLeaf (c : List (List ℤ)) (z : List ℤ) (n : ℕ) (M : ℤ)
    (hz : c.map (evalListInt (Bq L)) = z) (hlen : c.length ≤ P.length) (hq : QB n M c)
    (hM : 0 ≤ M) : EA P L D H where
  e := E.ql c
  z := z
  b := ⟨n, n, 1, M⟩
  hz := hz
  hok := by
    show decide (c.length ≤ P.length) = true
    rw [decide_eq_true_eq]; exact hlen
  hb := by
    have hn : fmax (c.map List.length) ≤ n := fmax_le _ fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact (hq l hl).1
    refine ⟨hn, hn, le_rfl, zmax_le hM _ fun x hx => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    refine zmax_le hM _ fun y hy => ?_
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy
    exact (hq l hl).2 c' hc'
  hM := zmax_nonneg _

end Leaves

/-! ## Packed rows -/

/-- `acc + ∑_{k<n} ((x >>> (wd k)) % 2^wd) · 2^(L k)` (linear loop on natural numbers). -/
def sp (wd L x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sp wd L x k (acc + ((x >>> (wd * k)) % 2 ^ wd) <<< (L * k))

lemma sp_eq (wd L x : ℕ) : ∀ n acc, sp wd L x n acc =
    acc + ∑ k ∈ Finset.range n, ((x >>> (wd * k)) % 2 ^ wd) * 2 ^ (L * k)
  | 0, acc => by simp [sp]
  | n + 1, acc => by
    rw [sp, sp_eq wd L x n, Finset.sum_range_succ, Nat.shiftLeft_eq]
    ring

lemma evalListInt_append_singleton (B c : ℤ) : ∀ l : List ℤ,
    evalListInt B (l ++ [c]) = evalListInt B l + B ^ l.length * c
  | [] => by simp [evalListInt]
  | a :: as => by
    simp only [List.cons_append, evalListInt, evalListInt_append_singleton B c as,
      List.length_cons, pow_succ]
    ring

lemma evalListInt_range (B : ℤ) (f : ℕ → ℤ) : ∀ n,
    evalListInt B ((List.range n).map f) = ∑ k ∈ Finset.range n, f k * B ^ k
  | 0 => by simp [evalListInt]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, evalListInt_append_singleton,
      evalListInt_range B f n, Finset.sum_range_succ, List.length_map, List.length_range]
    ring

lemma gs_eq_sum {L : ℕ} (hL : 0 < L) : ∀ n, gs L n = ∑ k ∈ Finset.range n, 2 ^ (L * k)
  | 0 => by simp [gs_zero]
  | n + 1 => by
    rw [gs_succ hL, gs_eq_sum hL n, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Packed value of a packed row. -/
def rowZ (wd L : ℕ) (p : ℕ × ℕ) : ℤ :=
  ((sp wd L p.2 p.1 0 : ℕ) : ℤ) - ((2 ^ (wd - 1) * gs L p.1 : ℕ) : ℤ)

lemma evalListInt_unpackRowE {L : ℕ} (hL : 0 < L) (wd : ℕ) (p : ℕ × ℕ) :
    evalListInt (Bq L) (unpackRowE wd p) = rowZ wd L p := by
  rw [unpackRowE, evalListInt_range, rowZ, sp_eq, gs_eq_sum hL, Finset.mul_sum]
  simp only [Int.ofNat_eq_natCast, Bq, sub_mul, Finset.sum_sub_distrib, Nat.zero_add]
  push_cast
  simp only [pow_mul]

lemma abs_unpackRowE {wd : ℕ} (hwd : 0 < wd) (p : ℕ × ℕ) :
    ∀ c ∈ unpackRowE wd p, |c| ≤ ((2 ^ (wd - 1) : ℕ) : ℤ) := by
  intro c hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
  have h2 : (2 : ℕ) ^ wd = 2 * 2 ^ (wd - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, wd = s + 1 := ⟨wd - 1, by omega⟩
    simp [pow_succ, mul_comm]
  have h1 : (p.2 >>> (wd * k)) % 2 ^ wd < 2 * 2 ^ (wd - 1) := by
    rw [← h2]; exact Nat.mod_lt _ (by positivity)
  simp only [Int.ofNat_eq_natCast]
  rw [abs_le]
  constructor
  · have : (0 : ℤ) ≤ (((p.2 >>> (wd * k)) % 2 ^ wd : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  · have : (((p.2 >>> (wd * k)) % 2 ^ wd : ℕ) : ℤ) < 2 * ((2 ^ (wd - 1) : ℕ) : ℤ) := by
      exact_mod_cast h1
    linarith

lemma length_unpackRowE (wd : ℕ) (p : ℕ × ℕ) : (unpackRowE wd p).length = p.1 := by
  simp [unpackRowE]

/-! ## Slices of packed literals -/

/-- Packed value of the `w^i`-slice of a packed literal. -/
def fsZ (L D : ℕ) (pl : PLitE) (i : ℕ) : List ℤ :=
  pl.2.map fun rows =>
    evalListInt ((2 ^ (L * D) : ℕ) : ℤ) ((rows.getD i []).map (rowZ pl.1 L))

/-- `|d - a| ≤ b` on naturals. -/
def cOK (a b d : ℕ) : Bool := decide (a ≤ d + b) && decide (d ≤ a + b)

lemma cOK_abs {a b d : ℕ} (h : cOK a b d = true) :
    |Int.ofNat d - Int.ofNat a| ≤ ((b : ℕ) : ℤ) := by
  simp only [cOK, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Int.ofNat_eq_natCast]
  rw [abs_le]
  constructor <;> omega

/-- Shape check of the `w^i`-slice: at most `bh` rows of at most `bq` coefficients. -/
def fsChk (D : ℕ) (pl : PLitE) (i bq bh bm : ℕ) : Bool :=
  decide (0 < pl.1) && decide (bq ≤ D) && pl.2.all fun rows =>
    decide ((rows.getD i []).length ≤ bh) && (rows.getD i []).all fun p => decide (p.1 ≤ bq) &&
      (List.range p.1).all fun k =>
        cOK (2 ^ (pl.1 - 1)) (2 ^ bm) ((p.2 >>> (pl.1 * k)) % 2 ^ pl.1)

lemma getD_map' {α β : Type*} (f : α → β) (d : α) : ∀ (l : List α) (i : ℕ),
    (l.map f).getD i (f d) = f (l.getD i d)
  | [], i => by simp
  | a :: as, 0 => by simp
  | a :: as, i + 1 => by simp

lemma wSlice_unpackLitE (pl : PLitE) (i : ℕ) :
    wSlice i (unpackLitE pl) =
      pl.2.map fun rows => [(rows.getD i []).map (unpackRowE pl.1)] := by
  simp only [wSlice, unpackLitE, List.map_map]
  refine List.map_congr_left fun rows _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact getD_map' (fun hs : List (ℕ × ℕ) => hs.map (unpackRowE pl.1)) [] rows i

lemma litZ_wSlice {L : ℕ} (hL : 0 < L) (D H : ℕ) (pl : PLitE) (i : ℕ) :
    litZ L D H (wSlice i (unpackLitE pl)) = fsZ L D pl i := by
  rw [wSlice_unpackLitE, litZ, fsZ, List.map_map]
  refine List.map_congr_left fun rows _ => ?_
  simp only [Function.comp_apply, evalList3, evalListInt2, List.map_cons, List.map_nil,
    evalListInt, mul_zero, add_zero, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => evalListInt_unpackRowE hL _ p

lemma fs_bounds {D : ℕ} {pl : PLitE} {i bq bh bm : ℕ} (h : fsChk D pl i bq bh bm = true) :
    litQ (wSlice i (unpackLitE pl)) ≤ D ∧
      BLe (litBnd D (wSlice i (unpackLitE pl))) ⟨bq, D * bh, 1, ((2 ^ bm : ℕ) : ℤ)⟩ := by
  simp only [fsChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hwd, hbq⟩, hall⟩ := h
  have hQ : litQ (wSlice i (unpackLitE pl)) ≤ bq := by
    rw [wSlice_unpackLitE]
    refine fmax_le _ fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨rows, hrows, rfl⟩ := hx
    refine fmax_le _ fun y hy => ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    refine fmax_le _ fun z hz => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [length_unpackRowE]
    exact ((hall rows hrows).2 p hp).1
  refine ⟨hQ.trans hbq, hQ, Nat.mul_le_mul_left _ ?_, ?_, ?_⟩
  · rw [wSlice_unpackLitE]
    refine fmax_le _ fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨rows, hrows, rfl⟩ := hx
    refine fmax_le _ fun y hy => ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton, List.length_map] at hy
    subst hy
    exact (hall rows hrows).1
  · rw [wSlice_unpackLitE]
    refine fmax_le _ fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨rows, hrows, rfl⟩ := hx
    simp
  · rw [wSlice_unpackLitE]
    have h0 : (0 : ℤ) ≤ ((2 ^ bm : ℕ) : ℤ) := Int.natCast_nonneg _
    refine zmax_le h0 _ fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨rows, hrows, rfl⟩ := hx
    refine zmax_le h0 _ fun y hy => ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    refine zmax_le h0 _ fun z hz => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    refine zmax_le h0 _ fun w hw => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact cOK_abs (((hall rows hrows).2 p hp).2 k hk)

section FsLeaf
variable {P : List ℤ} {L D H : ℕ}

/-- The `w^i`-slice of a packed literal as an annotated leaf (the zero leaf if the shape check
fails). -/
def fsLeaf (pl : PLitE) (i bq bh bm : ℕ) : EA P L D H :=
  if h : (decide (0 < L) && decide (pl.2.length ≤ P.length) && fsChk D pl i bq bh bm) = true then
    litLeaf (wSlice i (unpackLitE pl)) (fsZ L D pl i) ⟨bq, D * bh, 1, ((2 ^ bm : ℕ) : ℤ)⟩
      (litZ_wSlice (by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1) D H pl i)
      (by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simpa [wSlice, unpackLitE] using h.1.2)
      (fs_bounds (by simp only [Bool.and_eq_true] at h; exact h.2)).1
      (fs_bounds (by simp only [Bool.and_eq_true] at h; exact h.2)).2
  else zeroLeaf

lemma fsLeaf_e {pl : PLitE} {i bq bh bm : ℕ}
    (h : (decide (0 < L) && decide (pl.2.length ≤ P.length) && fsChk D pl i bq bh bm) = true) :
    (fsLeaf pl i bq bh bm : EA P L D H).e = E.lit (wSlice i (unpackLitE pl)) := by
  unfold fsLeaf
  split
  · rfl
  · contradiction

end FsLeaf

/-! ## Balanced digits are canonical digits -/

/-- Evaluation of a list of natural digits in base `2^L`. -/
def evN (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 2 ^ L * evN L cs

lemma ud_evN (L : ℕ) (o : ℤ) : ∀ l : List ℕ, (∀ c ∈ l, c < 2 ^ L) →
    ud L o l.length (evN L l) = l.map fun (c : ℕ) => ((c : ℤ) - o)
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c < 2 ^ L := h c (by simp)
    have h1 : (c + 2 ^ L * evN L cs) % 2 ^ L = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have h2 : (c + 2 ^ L * evN L cs) / 2 ^ L = evN L cs := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, Nat.zero_add]
    simp only [List.length_cons, evN, ud, h1, h2, List.map_cons]
    rw [ud_evN L o cs fun c' hc' => h c' (by simp [hc'])]

lemma evalListInt_add_gs {L : ℕ} (hL : 0 < L) (o : ℤ) : ∀ l : List ℤ, (∀ c ∈ l, 0 ≤ c + o) →
    evalListInt (Bq L) l + o * ((gs L l.length : ℕ) : ℤ) =
      ((evN L (l.map fun c => (c + o).toNat) : ℕ) : ℤ)
  | [], _ => by simp [evalListInt, evN, gs_zero]
  | c :: cs, h => by
    have ih := evalListInt_add_gs hL o cs fun c' hc' => h c' (by simp [hc'])
    have hc := h c (by simp)
    simp only [evalListInt, List.length_cons, List.map_cons, evN, gs_succ hL]
    push_cast
    rw [← ih, Int.toNat_of_nonneg hc]
    simp only [Bq]
    push_cast
    ring

lemma ud_eval {L : ℕ} (hL : 0 < L) (o : ℤ) (l : List ℤ)
    (h : ∀ c ∈ l, 0 ≤ c + o ∧ c + o < ((2 ^ L : ℕ) : ℤ)) :
    ud L o l.length (evalListInt (Bq L) l + o * ((gs L l.length : ℕ) : ℤ)).toNat = l := by
  rw [evalListInt_add_gs hL o l fun c hc => (h c hc).1, Int.toNat_natCast]
  have key := ud_evN L o (l.map fun c => (c + o).toNat) (by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    have h1 := (h c' hc').2
    have h0 := (h c' hc').1
    have : (((c' + o).toNat : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this)
  rw [List.length_map] at key
  rw [key, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply, id]
  rw [Int.toNat_of_nonneg (h c hc).1]
  ring

lemma bdN_aux1 (r m hh g : ℕ) :
    (r + 2 * hh * m) + hh * (1 + 2 * hh * g) = (r + hh) + 2 * hh * (m + hh * g) := by ring

lemma bdN_aux2 (r m hh g : ℕ) :
    (hh + r + 2 * hh * m) + hh * (1 + 2 * hh * g) = r + 2 * hh * (m + 1 + hh * g) := by ring

lemma bdN_eq_ud {k : ℕ} (hk : 0 < k) : ∀ (n M : ℕ),
    bdN k n M = ud k ((2 ^ (k - 1) : ℕ) : ℤ) n (M + 2 ^ (k - 1) * gs k n)
  | 0, M => rfl
  | n + 1, M => by
    have h2 : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
      simp [pow_succ, mul_comm]
    have hpos : 0 < 2 * 2 ^ (k - 1) := by positivity
    have hand : M &&& (2 ^ k - 1) = M % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod M k
    have hshr : M >>> k = M / 2 ^ k := Nat.shiftRight_eq_div_pow M k
    have hdm := Nat.mod_add_div M (2 ^ k)
    have hlt : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have ih : ∀ M', bdN k n M' = ud k ((2 ^ (k - 1) : ℕ) : ℤ) n (M' + 2 ^ (k - 1) * gs k n) :=
      bdN_eq_ud hk n
    unfold bdN
    rw [ud, hand, hshr, gs_succ hk]
    rw [h2] at *
    generalize 2 ^ (k - 1) = hh at *
    generalize hr : M % (2 * hh) = r at *
    generalize hm : M / (2 * hh) = m at *
    subst hdm
    split_ifs with hc
    · rw [bdN_aux1, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, ih]
      congr 1
      push_cast
      ring
    · obtain ⟨r', rfl⟩ : ∃ r', r = hh + r' := ⟨r - hh, by omega⟩
      rw [bdN_aux2, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, ih]
      congr 1
      push_cast
      ring

lemma evalListInt_neg (B : ℤ) : ∀ l : List ℤ,
    evalListInt B (l.map fun c => -c) = -evalListInt B l
  | [] => by simp [evalListInt]
  | c :: cs => by
    simp only [List.map_cons, evalListInt, evalListInt_neg B cs]
    ring

lemma bdN_eval {k : ℕ} (hk : 0 < k) (l : List ℤ)
    (hl : ∀ c ∈ l, |c| < ((2 ^ (k - 1) : ℕ) : ℤ)) (h0 : 0 ≤ evalListInt (Bq k) l) :
    bdN k l.length (evalListInt (Bq k) l).natAbs = l := by
  have h2 : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ, mul_comm]
  have key := ud_eval hk ((2 ^ (k - 1) : ℕ) : ℤ) l (fun c hc => by
    have := abs_lt.mp (hl c hc)
    constructor <;> linarith)
  rw [bdN_eq_ud hk]
  have e : (evalListInt (Bq k) l).natAbs + 2 ^ (k - 1) * gs k l.length =
      (evalListInt (Bq k) l + ((2 ^ (k - 1) : ℕ) : ℤ) * ((gs k l.length : ℕ) : ℤ)).toNat := by
    apply Int.ofNat.inj
    have hg : (0 : ℤ) ≤ ((2 ^ (k - 1) : ℕ) : ℤ) * ((gs k l.length : ℕ) : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    simp only [Int.ofNat_eq_natCast]
    rw [Int.toNat_of_nonneg (add_nonneg h0 hg)]
    push_cast
    rw [abs_of_nonneg h0]
  rw [e]
  exact key

/-- **The balanced digits of the value of a digit list with room are the list itself.** -/
theorem bdZ_eval {k : ℕ} (hk : 0 < k) (l : List ℤ)
    (hl : ∀ c ∈ l, |c| < ((2 ^ (k - 1) : ℕ) : ℤ)) :
    bdZ k l.length (evalListInt (Bq k) l) = l := by
  unfold bdZ
  split_ifs with h0
  · exact bdN_eval hk l hl h0
  · have h1 := bdN_eval hk (l.map fun c => -c)
      (by
        intro c hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        rw [abs_neg]; exact hl c' hc')
      (by rw [evalListInt_neg]; linarith)
    rw [List.length_map, evalListInt_neg, Int.natAbs_neg] at h1
    rw [h1, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun c _ => by simp

/-- Under the mask test with one bit to spare, the balanced digits are the canonical digits. -/
theorem bdZ_eq_dg {k t n : ℕ} {V : ℤ} (ht : 0 < t) (htk : t < k) (h : mk k t n V = true) :
    bdZ k n V = dg k t n V := by
  obtain ⟨h1, h2⟩ := dg_spec (by omega) ht htk.le h
  have key := bdZ_eval (by omega : 0 < k) (dg k t n V) (fun c hc => lt_of_le_of_lt (h1 c hc) (by
    have : (2 : ℕ) ^ (t - 1) < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this))
  rwa [length_dg, h2] at key

end Fast
end Elim
end Saari.EqualMass
