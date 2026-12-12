import Saari.EqualMassDimOne.TriangleRPFast
import Saari.EqualMassDimOne.TriangleMarchCore

/-!
# Equal-Mass: [degree-2, scale-1 copy for the golden profile; produced mechanically, checked by the kernel] node-specialised program checker over `ℤ[α]/(P)[q]` (`0 sorry`)

A march program (`List RP.Ins`, generic literals in `(α; w, h, q)`) is run at an integer node
`(h, w) = (h0, w0)`: every register is ONE integer, the Kronecker value of a polynomial in
`(α, q)` with `α` in the inner slots (`D` slots of `L` bits per `q`-coefficient).  Products are
reduced modulo the monic `P(α)` (`Pl = [p_0, …, p_{d-1}, 1]`) by an untrusted quotient hint
`qv`: the kernel forms `z' = z - Pz * qv`, tests the digit boxes of `z'` and `qv` by one mask
each and the size condition of the Kronecker identity `F = F' + P * Q`.  Nothing is assumed about
the hint.  `checkN_sound`: the register values at any root `x` of `P` in a commutative ring and
any `q` form a `RP.Trace x q h0 w0 prog`, so that the generic glue of `MarchCore`
(`recs_sound`, `test_sound`) applies unchanged.  The checker is profile independent.
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace GC
open RP

/-! ## Specialisation of a literal at `(h, w) = (h0, w0)` -/

def sp2 (h0 : ℤ) : List (List ℤ) → List ℤ
  | [] => []
  | r :: rs => ladd r (lsmul h0 (sp2 h0 rs))

def sp1 (h0 w0 : ℤ) : List (List (List ℤ)) → List ℤ
  | [] => []
  | r :: rs => ladd (sp2 h0 r) (lsmul w0 (sp1 h0 w0 rs))

def cons0 : List ℤ → List (List ℤ) → List (List ℤ)
  | vs, [] => vs.map fun v => [v]
  | [], r :: rs => (0 :: r) :: cons0 [] rs
  | v :: vs, r :: rs => (v :: r) :: cons0 vs rs

/-- Transposition `α → q` into `q → α`. -/
def tr : List (List ℤ) → List (List ℤ)
  | [] => []
  | c :: cs => cons0 c (tr cs)

/-- The rows (`w`-singleton, `q`, then `α`) of the specialised literal. -/
def specRows (h0 w0 : ℤ) (a : Lit) : List (List (List ℤ)) := [tr (a.map (sp1 h0 w0))]

/-! ## The checker -/

/-- Constants of a run. `R12`, `Pz`, `bP` are certified (see `Cx.Good`); the others only feed
the quotient hint. -/
structure Cx where
  L : ℕ
  D : ℕ
  H : ℕ
  J : ℕ
  tq : ℕ
  h0 : ℤ
  w0 : ℤ
  R12 : ℕ
  Pz : ℤ
  bP : Bnd
  OFF : ℕ
  M12 : ℕ
  O12 : ℕ
  Sz : ℤ

abbrev V := ℤ × Bnd

def chkR2 (y : ℤ) (mask : ℕ) : Bool := decide (0 ≤ y) && Nat.beq (y.toNat &&& mask) y.toNat

/-- Digit test: `x + R <<< t` has all its bits inside `(2^(t+1) - 1) * R`. -/
def chkR (t R : ℕ) (x : ℤ) : Bool := chkR2 (x + ((R <<< t : ℕ) : ℤ)) ((2 ^ (t + 1) - 1) * R)

/-- Box test for `α`-length `2`, `q`-length `dh`, `|digit| ≤ M`. -/
def chkBox (cx : Cx) (dh : ℕ) (M x : ℤ) : Bool :=
  decide (1 ≤ M) && decide (2 * M < ((2 ^ cx.L : ℕ) : ℤ)) && decide (dh ≤ cx.H) &&
    chkR (Nat.log2 M.toNat) (cx.R12 &&& (2 ^ (cx.L * cx.D * dh) - 1)) x

def qh3 (cx : Cx) (off msk o12 : ℕ) (z : ℤ) : ℤ :=
  ((((((((z + (off : ℤ)).toNat >>> (2 * cx.L)) &&& msk : ℕ) : ℤ) - (o12 : ℤ)) * cx.Sz +
    (off : ℤ)).toNat >>> (1 * cx.L)) &&& msk : ℕ) - (o12 : ℤ)

def qh2 (cx : Cx) (m : ℕ) (z : ℤ) : ℤ := qh3 cx (cx.OFF &&& m) (cx.M12 &&& m) (cx.O12 &&& m) z

/-- The (untrusted) quotient hint of `z` by `P`. -/
def quoHint (cx : Cx) (dh : ℕ) (z : ℤ) : ℤ := qh2 cx (2 ^ (cx.L * cx.D * dh) - 1) z

def bR (cx : Cx) (dh : ℕ) (M : ℤ) : Bnd := ⟨2, cx.D * dh, 1, M⟩

def redX (cx : Cx) (dh : ℕ) (M : ℤ) (bp : Bnd) (qv z' : ℤ) : Option V :=
  if chkBox cx dh M z' && chkBox cx dh ((2 ^ cx.tq : ℕ) : ℤ) qv &&
      kronOK cx.L cx.D cx.H ((bp.join (bR cx dh M)).join (cx.bP.prod (bR cx dh ((2 ^ cx.tq : ℕ) : ℤ))))
  then some (z', bR cx dh M) else none

def redW (cx : Cx) (dh : ℕ) (M : ℤ) (z : ℤ) (bp : Bnd) (qv : ℤ) : Option V :=
  redX cx dh M bp qv (z - cx.Pz * qv)

def redV (cx : Cx) (dh : ℕ) (M : ℤ) (z : ℤ) (bp : Bnd) : Option V :=
  redW cx dh M z bp (quoHint cx dh z)

def divX (cx : Cx) (dh : ℕ) (M : ℤ) (vi vj : V) (N : ℤ) : Option V :=
  if decide (vj.1 * N = vi.1) && chkBox cx dh M N &&
      kronOK cx.L cx.D cx.H ((vj.2.prod (bR cx dh M)).join vi.2)
  then some (N, bR cx dh M) else none

def litV (cx : Cx) (rows : List (List (List ℤ))) : Option V :=
  if litOKF cx.D [rows] then
    some (evalList3 (Bq cx.L) ((2 ^ (cx.L * cx.D) : ℕ) : ℤ) ((2 ^ (cx.L * (cx.D * cx.H)) : ℕ) : ℤ) rows,
      litBndF cx.D [rows])
  else none

/-- One instruction; `hs` are the hints of the products (`0`: no reduction; otherwise
`t + 1 + dh * 2^16`: reduce, remainder with `q`-length `dh` and digits `≤ 2^t`). -/
def stepV (cx : Cx) (litF : Lit → Option V) (g : ℕ → V) (hs : List ℕ) : Ins → Option (V × List ℕ)
  | .lit a => (litF a).map fun v => (v, hs)
  | .atom _ => none
  | .add i j => some (((g i).1 + (g j).1, (g i).2.join (g j).2), hs)
  | .sub i j => some (((g i).1 - (g j).1, (g i).2.join (g j).2), hs)
  | .mul i j =>
    match hs with
    | [] => none
    | h :: hs' =>
      if h = 0 then some (((g i).1 * (g j).1, (g i).2.prod (g j).2), hs')
      else (redV cx (h >>> 16) ((2 ^ (h % 2 ^ 16 - 1) : ℕ) : ℤ) ((g i).1 * (g j).1)
        ((g i).2.prod (g j).2)).map fun v => (v, hs')
  | .div i j _ dh _ M => (divX cx dh M (g i) (g j) ((g i).1 / (g j).1)).map fun v => (v, hs)
  | .zero i => if decide ((g i).1 = 0) && kronOK cx.L cx.D cx.H (g i).2 then some ((0, B0), hs) else none

def walkV (cx : Cx) (litF : ℕ → Lit → Option V) : List Ins → List ℕ → ℕ → ℕ → List V → List (List V) → Bool
  | [], _, _, _, _, _ => true
  | ins :: rest, hs, n, c, cur, blks =>
    match stepV cx (litF n) (getF (0, B0) n c cur blks) hs ins with
    | none => false
    | some (v, hs') =>
      if c + 1 = 128 then walkV cx litF rest hs' (n + 1) 0 [] ((v :: cur) :: blks)
      else walkV cx litF rest hs' (n + 1) (c + 1) (v :: cur) blks

/-- The constants of a run from the parameters; `S` are the coefficients of the hint series. -/
def mkCx (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) : Cx where
  L := L
  D := D
  H := H
  J := J
  tq := tq
  h0 := h0
  w0 := w0
  R12 := geomN (2 ^ L) 2 * geomN (2 ^ (L * D)) H
  Pz := evalList3 (Bq L) ((2 ^ (L * D) : ℕ) : ℤ) ((2 ^ (L * (D * H)) : ℕ) : ℤ) [[Pl]]
  bP := litBndF D [[[Pl]]]
  OFF := (geomN (2 ^ L) D <<< (L - 1)) * geomN (2 ^ (L * D)) H
  M12 := (2 ^ (2 * L) - 1) * geomN (2 ^ (L * D)) H
  O12 := (geomN (2 ^ L) 2 <<< (L - 1)) * geomN (2 ^ (L * D)) H
  Sz := evalListInt (Bq L) S

/-- The certificate of a node run with a literal handler `litF` (register index, literal). -/
def checkG (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) (litF : Cx → ℕ → Lit → Option V)
    (prog : List Ins) (hs : List ℕ) : Bool :=
  decide (1 ≤ L) && decide (2 ≤ D) && decide (0 < H) && Nat.ble (H * D) (2 ^ J) &&
    litOKF D [[[Pl]]] &&
    walkV (mkCx L D H J tq Pl S h0 w0) (litF (mkCx L D H J tq Pl S h0 w0)) prog hs 0 0 [] []

/-- The list-based literal handler. -/
def litL (cx : Cx) (_ : ℕ) (a : Lit) : Option V := litV cx (specRows cx.h0 cx.w0 a)

/-- The kernel-checked certificate of a node run. -/
def checkN (L D H J tq : ℕ) (Pl S : List ℤ) (h0 w0 : ℤ) (prog : List Ins) (hs : List ℕ) : Bool :=
  checkG L D H J tq Pl S h0 w0 litL prog hs

/-! ## Soundness -/

section Val
variable {K : Type*} [CommRing K]

lemma evL1_ladd (q : K) : ∀ a b : List ℤ, evL1 q (ladd a b) = evL1 q a + evL1 q b
  | [], b => by simp [ladd, evL1]
  | x :: xs, [] => by simp [ladd, evL1]
  | x :: xs, y :: ys => by
    simp only [ladd, evL1, evL1_ladd q xs ys, Int.cast_add]; ring

lemma evL1_lsmul (q : K) (c : ℤ) : ∀ l : List ℤ, evL1 q (lsmul c l) = c * evL1 q l
  | [] => by simp [lsmul, evL1]
  | y :: ys => by
    have ih := evL1_lsmul q c ys
    simp only [lsmul, List.map_cons, evL1, Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma evL1_sp2 (q : K) (h0 : ℤ) : ∀ r, evL1 q (sp2 h0 r) = evL2 q (h0 : K) r
  | [] => by simp [sp2, evL1, evL2]
  | r :: rs => by rw [sp2, evL1_ladd, evL1_lsmul, evL1_sp2 q h0 rs, evL2]

lemma evL1_sp1 (q : K) (h0 w0 : ℤ) : ∀ r, evL1 q (sp1 h0 w0 r) = evL3 q (h0 : K) (w0 : K) r
  | [] => by simp [sp1, evL1, evL3]
  | r :: rs => by rw [sp1, evL1_ladd, evL1_lsmul, evL1_sp2, evL1_sp1 q h0 w0 rs, evL3]

lemma evL2_map_single (x q : K) : ∀ vs : List ℤ, evL2 x q (vs.map fun v => [v]) = evL1 q vs
  | [] => by simp [evL2, evL1]
  | v :: vs => by simp [evL2, evL1, evL2_map_single x q vs]

lemma evL2_cons0 (x q : K) : ∀ (rows : List (List ℤ)) (c : List ℤ),
    evL2 x q (cons0 c rows) = evL1 q c + x * evL2 x q rows
  | [], c => by simp [cons0, evL2_map_single, evL2]
  | r :: rs, [] => by
    simp only [cons0, evL2, evL1, evL2_cons0 x q rs [], Int.cast_zero]; ring
  | r :: rs, v :: vs => by
    simp only [cons0, evL2, evL1, evL2_cons0 x q rs vs]; ring

lemma evL2_tr (x q : K) : ∀ cs : List (List ℤ), evL2 x q (tr cs) = lev x (cs.map (evL1 q))
  | [] => by simp [tr, evL2, lev]
  | c :: cs => by rw [tr, evL2_cons0, evL2_tr x q cs]; rfl

/-- The specialised literal has the value of the literal at the node. -/
theorem specRows_val (x q : K) (h0 w0 : ℤ) (a : Lit) :
    eval3 x q 1 (listToPoly3 (specRows h0 w0 a)) = litVal x q (h0 : K) (w0 : K) a := by
  rw [eval3_listToPoly3, specRows, evL3, evL3, evL2_tr, litVal, List.map_map]
  simp only [mul_zero, add_zero]
  congr 1
  exact List.map_congr_left fun r _ => evL1_sp1 q h0 w0 r

end Val

/-- Invariant of a register: Kronecker value, bound. -/
def Iv (cx : Cx) (v : V) (p : Poly3Z) : Prop :=
  evB cx.L cx.D cx.H p = v.1 ∧ PB cx.D v.2 p ∧ 0 ≤ v.2.M

/-- The certified constants. -/
structure Good (cx : Cx) (Pl : List ℤ) : Prop where
  hL : 1 ≤ cx.L
  hD : 2 ≤ cx.D
  hH : 0 < cx.H
  hJ : cx.H * cx.D ≤ 2 ^ cx.J
  hR : cx.R12 = geomN (2 ^ cx.L) 2 * geomN (2 ^ (cx.L * cx.D)) cx.H
  hPz : evB cx.L cx.D cx.H (listToPoly3 [[Pl]]) = cx.Pz
  hbP : PB cx.D cx.bP (listToPoly3 [[Pl]])
  hbM : 0 ≤ cx.bP.M

lemma Iv_default (cx : Cx) : Iv cx (0, B0) 0 := ⟨map_zero _, PB_zero le_rfl, le_rfl⟩

lemma evB_list (L D H : ℕ) (rows : List (List (List ℤ))) :
    evB L D H (listToPoly3 rows) =
      evalList3 (Bq L) ((2 ^ (L * D) : ℕ) : ℤ) ((2 ^ (L * (D * H)) : ℕ) : ℤ) rows := by
  have e1 : ((2 ^ (L * D) : ℕ) : ℤ) = Bq L ^ D := by simp [Bq, pow_mul]
  have e2 : ((2 ^ (L * (D * H)) : ℕ) : ℤ) = Bq L ^ (D * H) := by simp [Bq, pow_mul]
  rw [e1, e2]
  simp only [evB, Bq]
  exact eval_listToPoly3 _ _ _ rows

lemma litV_sound {cx : Cx} (hD : 0 < cx.D) {rows : List (List (List ℤ))} {v : V}
    (h : litV cx rows = some v) : Iv cx v (listToPoly3 rows) := by
  unfold litV at h
  split_ifs at h with hc
  cases h
  rw [litOKF_eq] at hc
  refine ⟨evB_list _ _ _ rows, ?_, ?_⟩
  · show PB cx.D (litBndF cx.D [rows]) (listToPoly3 rows)
    rw [litBndF_eq]
    exact PB_lit hD hc _ (by simp)
  · show 0 ≤ (litBndF cx.D [rows]).M
    rw [litBndF_eq]; exact litM_nonneg _

open Finset in
lemma boxR_trunc {L D H dh : ℕ} (hL : 1 ≤ L) (hD : 2 ≤ D) (hH : 0 < H) (hh : dh ≤ H) :
    (geomN (2 ^ L) 2 * geomN (2 ^ (L * D)) H) &&& (2 ^ (L * D * dh) - 1) = boxR L D H 2 dh 1 := by
  have two : ∀ k, 1 ≤ k → 2 ≤ 2 ^ k := fun k hk => by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hLD : 1 ≤ L * D := Nat.mul_pos hL (by omega)
  have h1 : geomN (2 ^ (L * (D * H))) 1 = 1 := by
    have := two (L * (D * H)) (Nat.mul_pos hL (Nat.mul_pos (by omega) hH))
    unfold geomN
    rw [pow_one]
    exact Nat.div_self (by omega)
  have hgb : geomN (2 ^ L) 2 < 2 ^ (L * D) := by
    rw [geomN_eq _ _ (two L hL)]
    calc ∑ i ∈ range 2, (2 ^ L) ^ i = ∑ i ∈ range 2, (fun _ => 1) i * (2 ^ L) ^ i := by simp
      _ < (2 ^ L) ^ 2 := sum_lt_pow (2 ^ L) 2 (fun _ => 1) (fun _ _ => by have := two L hL; omega)
      _ = 2 ^ (L * 2) := by rw [pow_mul]
      _ ≤ 2 ^ (L * D) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left L hD)
  unfold boxR
  rw [h1, mul_one, Nat.and_two_pow_sub_one_eq_mod, geomN_eq _ H (two _ hLD), geomN_eq _ dh (two _ hLD)]
  obtain ⟨m, rfl⟩ : ∃ m, H = dh + m := ⟨H - dh, by omega⟩
  have e3 : 2 ^ (L * D * dh) = (2 ^ (L * D)) ^ dh := by rw [← pow_mul]
  have e4 : geomN (2 ^ L) 2 * ∑ x ∈ range m, (2 ^ (L * D)) ^ (dh + x) =
      (2 ^ (L * D)) ^ dh * (geomN (2 ^ L) 2 * ∑ x ∈ range m, (2 ^ (L * D)) ^ x) := by
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => by rw [pow_add]; ring
  rw [sum_range_add, e3, mul_add, e4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [mul_sum]
  have := sum_lt_pow (2 ^ (L * D)) dh (fun _ => geomN (2 ^ L) 2) (fun _ _ => hgb)
  simpa using this

lemma chkBox_chk {cx : Cx} {Pl : List ℤ} (hG : Good cx Pl) {dh : ℕ} {M x : ℤ}
    (h : chkBox cx dh M x = true) : 1 ≤ M ∧ chk cx.L cx.D cx.H 2 dh 1 M x 0 cx.J = true := by
  simp only [chkBox, chkR, chkR2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hM1, hM2⟩, hdh⟩, hy, hb⟩ := h
  rw [hG.hR, boxR_trunc hG.hL hG.hD hG.hH hdh] at hy hb
  refine ⟨hM1, chk_of_chkM ?_⟩
  simp only [chkM, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]
  have hD0 : 0 < cx.D := by have := hG.hD; omega
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hG.hL, hM1⟩, ?_⟩, hD0⟩, hG.hH⟩, hG.hD⟩, hdh⟩, by simpa using hG.hJ⟩, hy⟩, hb⟩
  have := hM2
  push_cast at this
  exact this

lemma Iv_dec {cx : Cx} {Pl : List ℤ} (hG : Good cx Pl) {dh : ℕ} {M x : ℤ}
    (h : chkBox cx dh M x = true) : Iv cx (x, bR cx dh M) (dec cx.L cx.D cx.H x 0 cx.J) := by
  obtain ⟨hM, hc⟩ := chkBox_chk hG h
  have hM0 : (0 : ℤ) ≤ M := by linarith
  refine ⟨by rw [evB_dec, pow_zero, mul_one], ?_, hM0⟩
  exact PB_dec hM0 hG.hD (by have := hG.hD; omega) hc

lemma kron_eq3 {cx : Cx} (hD0 : 0 < cx.D) (hH : 0 < cx.H) (A B P' C : Poly3Z) {b : Bnd}
    (hPB : PB cx.D b (A - B - P' * C)) (hM : 0 ≤ b.M) (hk : kronOK cx.L cx.D cx.H b = true)
    (hev : evB cx.L cx.D cx.H A =
      evB cx.L cx.D cx.H B + evB cx.L cx.D cx.H P' * evB cx.L cx.D cx.H C) : A = B + P' * C := by
  have h0 := kron_zero cx.L cx.D cx.H hPB hM hk hD0 hH (by
    rw [map_sub (evB cx.L cx.D cx.H) (A - B) (P' * C), map_sub (evB cx.L cx.D cx.H) A B,
      map_mul (evB cx.L cx.D cx.H), hev]
    ring)
  have h0' : A - B - P' * C = 0 := h0
  have h1 : A - B = P' * C := sub_eq_zero.mp h0'
  exact (sub_eq_iff_eq_add' (a := A) (b := B) (c := P' * C)).mp h1

lemma kron_eq2 {cx : Cx} (hD0 : 0 < cx.D) (hH : 0 < cx.H) (A B C : Poly3Z) {b : Bnd}
    (hPB : PB cx.D b (B * C - A)) (hM : 0 ≤ b.M) (hk : kronOK cx.L cx.D cx.H b = true)
    (hev : evB cx.L cx.D cx.H B * evB cx.L cx.D cx.H C = evB cx.L cx.D cx.H A) : B * C = A := by
  have h0 : B * C - A = 0 := kron_zero cx.L cx.D cx.H hPB hM hk hD0 hH (by
    rw [map_sub (evB cx.L cx.D cx.H) (B * C) A, map_mul (evB cx.L cx.D cx.H), hev, sub_self])
  exact sub_eq_zero.mp h0

section Step
variable {K : Type*} [CommRing K]

/-- The relation proved for the polynomial `p` of a new register. -/
def RelS (φ : Poly3Z →+* K) (lv : Lit → K) (gp : ℕ → Poly3Z) (p : Poly3Z) : Ins → Prop
  | .lit a => φ p = lv a
  | .atom _ => False
  | .add i j => φ p = φ (gp i) + φ (gp j)
  | .sub i j => φ p = φ (gp i) - φ (gp j)
  | .mul i j => φ p = φ (gp i) * φ (gp j)
  | .div i j _ _ _ _ => φ (gp j) * φ p = φ (gp i)
  | .zero i => φ (gp i) = 0

theorem stepV_sound {cx : Cx} {Pl : List ℤ} (hG : Good cx Pl) (φ : Poly3Z →+* K)
    (hP : φ (listToPoly3 [[Pl]]) = 0) (lv : Lit → K) (litF : Lit → Option V)
    (g : ℕ → V) (gp : ℕ → Poly3Z) (hg : ∀ i, Iv cx (g i) (gp i)) (hs : List ℕ) (ins : Ins)
    (hlit : ∀ a v, ins = .lit a → litF a = some v → ∃ p, Iv cx v p ∧ φ p = lv a)
    (v : V) (hs' : List ℕ) (h : stepV cx litF g hs ins = some (v, hs')) :
    ∃ p, Iv cx v p ∧ RelS φ lv gp p ins := by
  have hD0 : 0 < cx.D := by have := hG.hD; omega
  cases ins with
  | lit a =>
    simp only [stepV, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v', hv', rfl, _⟩ := h
    exact hlit a v' rfl hv'
  | atom k => simp [stepV] at h
  | add i j =>
    simp only [stepV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    obtain ⟨e1, b1, m1⟩ := hg i
    obtain ⟨e2, b2, m2⟩ := hg j
    exact ⟨gp i + gp j, ⟨by rw [map_add, e1, e2], PB_add b1 b2, add_nonneg m1 m2⟩, map_add φ _ _⟩
  | sub i j =>
    simp only [stepV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    obtain ⟨e1, b1, m1⟩ := hg i
    obtain ⟨e2, b2, m2⟩ := hg j
    exact ⟨gp i - gp j, ⟨by rw [map_sub (evB cx.L cx.D cx.H) (gp i) (gp j), e1, e2], PB_sub b1 b2, add_nonneg m1 m2⟩, map_sub φ _ _⟩
  | mul i j =>
    obtain ⟨e1, b1, m1⟩ := hg i
    obtain ⟨e2, b2, m2⟩ := hg j
    have hprod : PB cx.D ((g i).2.prod (g j).2) (gp i * gp j) := PB_mul b1 b2 m1 m2
    cases hs with
    | nil => simp [stepV] at h
    | cons hh hs0 =>
      simp only [stepV] at h
      by_cases h0 : hh = 0
      · rw [ite_eq_left h0] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨gp i * gp j, ⟨by rw [map_mul, e1, e2], hprod, prod_M_nonneg m1 m2⟩, map_mul φ _ _⟩
      · rw [ite_eq_right h0] at h
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v', hv', rfl, _⟩ := h
        unfold redV redW redX at hv'
        split_ifs at hv' with hc
        cases hv'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨c1, c2⟩, c3⟩ := hc
        have I1 := Iv_dec hG c1
        have I2 := Iv_dec hG c2
        have hPQ := PB_mul hG.hbP I2.2.1 hG.hbM I2.2.2
        have hG0 := PB_sub (PB_sub hprod I1.2.1) hPQ
        have e := kron_eq3 hD0 hG.hH _ _ _ _ hG0
          (add_nonneg (add_nonneg (prod_M_nonneg m1 m2) I1.2.2) (prod_M_nonneg hG.hbM I2.2.2)) c3 (by
            rw [map_mul (evB cx.L cx.D cx.H), e1, e2, I1.1, I2.1, hG.hPz]
            dsimp only
            ring)
        refine ⟨_, I1, ?_⟩
        show φ _ = φ (gp i) * φ (gp j)
        rw [← map_mul, e, map_add, map_mul, hP, zero_mul, add_zero]
  | div i j a dh c M =>
    obtain ⟨e1, b1, m1⟩ := hg i
    obtain ⟨e2, b2, m2⟩ := hg j
    simp only [stepV, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v', hv', rfl, _⟩ := h
    unfold divX at hv'
    split_ifs at hv' with hc
    cases hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have I1 := Iv_dec hG c2
    have hG0 := PB_sub (PB_mul b2 I1.2.1 m2 I1.2.2) b1
    have e := kron_eq2 hD0 hG.hH _ _ _ hG0 (add_nonneg (prod_M_nonneg m2 I1.2.2) m1) c3 (by
      rw [e1, e2, I1.1]; exact c1)
    refine ⟨_, I1, ?_⟩
    show φ (gp j) * φ _ = φ (gp i)
    rw [← map_mul, e]
  | zero i =>
    obtain ⟨e1, b1, m1⟩ := hg i
    simp only [stepV] at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hz := kron_zero cx.L cx.D cx.H b1 m1 hc.2 hD0 hG.hH (by rw [e1]; exact hc.1)
    exact ⟨0, Iv_default cx, by show φ (gp i) = 0; rw [hz, map_zero]⟩

/-- The relation proved for register `r` (operands are earlier registers). -/
def RelT (kv : ℕ → K) (lv : Lit → K) (r : ℕ) : Ins → Prop
  | .lit a => kv r = lv a
  | .atom _ => True
  | .add i j => i < r → j < r → kv r = kv i + kv j
  | .sub i j => i < r → j < r → kv r = kv i - kv j
  | .mul i j => i < r → j < r → kv r = kv i * kv j
  | .div i j _ _ _ _ => i < r → j < r → kv j * kv r = kv i
  | .zero i => i < r → kv i = 0

theorem walkV_sound {cx : Cx} {Pl : List ℤ} (hG : Good cx Pl) (φ : Poly3Z →+* K)
    (hP : φ (listToPoly3 [[Pl]]) = 0) (lv : Lit → K) (litF : ℕ → Lit → Option V) :
    ∀ (rest : List Ins) (hs : List ℕ) (acc : List V) (ps : List Poly3Z) (n c : ℕ) (cur : List V)
      (blks : List (List V)), SInv acc n c cur blks → acc.length = ps.length →
      (∀ i, Iv cx (acc.getD i (0, B0)) (ps.getD i 0)) →
      (∀ k a v, rest[k]? = some (.lit a) → litF (n + k) a = some v → ∃ p, Iv cx v p ∧ φ p = lv a) →
      walkV cx litF rest hs n c cur blks = true →
      ∃ ps' : List Poly3Z, ps'.length = rest.length ∧ ∀ k ins, rest[k]? = some ins →
        RelT (fun r => φ ((ps ++ ps').getD r 0)) lv (ps.length + k) ins
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => ⟨[], rfl, by simp⟩
  | ins :: rest, hs, acc, ps, n, c, cur, blks, hS, hlen, hI, hlit, h => by
    have gz : getF (0, B0) n c cur blks = fun i => acc.getD i (0, B0) :=
      funext fun i => getF_eq hS _ i
    rw [walkV, gz] at h
    cases hst : stepV cx (litF n) (fun i => acc.getD i (0, B0)) hs ins with
    | none => rw [hst] at h; simp at h
    | some vh =>
      obtain ⟨v, hs'⟩ := vh
      rw [hst] at h
      change (if c + 1 = 128 then _ else _) = true at h
      obtain ⟨p, hp, hrel⟩ := stepV_sound hG φ hP lv (litF n) _ (fun i => ps.getD i 0) hI hs ins
        (fun a v hins hv => hlit 0 a v (by simp [hins]) (by simpa using hv)) v hs' hst
      have hI' : ∀ i, Iv cx ((acc ++ [v]).getD i (0, B0)) ((ps ++ [p]).getD i 0) := by
        intro i
        rcases lt_trichotomy i acc.length with hi | hi | hi
        · have := hI i
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
            List.getElem?_append_left (hlen ▸ hi)] at this ⊢
          exact this
        · subst hi
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl _), hlen, List.getElem?_append_right (le_refl _)]
          simpa using hp
        · simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show (acc ++ [v]).length ≤ i by simp; omega),
            List.getElem?_eq_none (show (ps ++ [p]).length ≤ i by simp; omega), Option.getD_none]
          exact Iv_default cx
      have hlit' : ∀ k a v, rest[k]? = some (.lit a) → litF (n + 1 + k) a = some v →
          ∃ p, Iv cx v p ∧ φ p = lv a := fun k a v hk hv =>
        hlit (k + 1) a v (by simpa using hk) (by rw [← hv]; congr 1; omega)
      have key : ∃ ps'' : List Poly3Z, ps''.length = rest.length ∧ ∀ k ins, rest[k]? = some ins →
          RelT (fun r => φ (((ps ++ [p]) ++ ps'').getD r 0)) lv ((ps ++ [p]).length + k) ins := by
        by_cases hc : c + 1 = 128
        · rw [ite_eq_left hc] at h
          exact walkV_sound hG φ hP lv litF rest hs' (acc ++ [v]) (ps ++ [p]) (n + 1) 0 [] _
            (SInv_roll hS v hc) (by simp [hlen]) hI' hlit' h
        · rw [ite_eq_right hc] at h
          exact walkV_sound hG φ hP lv litF rest hs' (acc ++ [v]) (ps ++ [p]) (n + 1) (c + 1) _ _
            (SInv_push hS v) (by simp [hlen]) hI' hlit' h
      obtain ⟨ps'', hl'', hr''⟩ := key
      refine ⟨p :: ps'', by simp [hl''], ?_⟩
      intro k ins' hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        have e0 : ∀ i, i < ps.length → (ps ++ p :: ps'').getD i 0 = ps.getD i 0 := fun i hi => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        have er : (ps ++ p :: ps'').getD ps.length 0 = p := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases ins with
        | lit a => simpa only [RelT, RelS, Nat.add_zero, er] using hrel
        | atom k => trivial
        | add i j =>
          intro hi hj
          simp only [Nat.add_zero] at hi hj ⊢
          simpa only [RelS, er, e0 i hi, e0 j hj] using hrel
        | sub i j =>
          intro hi hj
          simp only [Nat.add_zero] at hi hj ⊢
          simpa only [RelS, er, e0 i hi, e0 j hj] using hrel
        | mul i j =>
          intro hi hj
          simp only [Nat.add_zero] at hi hj ⊢
          simpa only [RelS, er, e0 i hi, e0 j hj] using hrel
        | div i j a dh c M =>
          intro hi hj
          simp only [Nat.add_zero] at hi hj ⊢
          simpa only [RelS, er, e0 i hi, e0 j hj] using hrel
        | zero i =>
          intro hi
          simp only [Nat.add_zero] at hi ⊢
          simpa only [RelS, e0 i hi] using hrel
      | succ k =>
        have := hr'' k ins' (by simpa using hk)
        have e : (ps ++ [p]).length + k = ps.length + (k + 1) := by simp; omega
        rw [e, List.append_assoc] at this
        exact this

end Step

/-- **Soundness of a node run** with a literal handler. -/
theorem checkG_sound {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ}
    {litF : Cx → ℕ → Lit → Option V} {prog : List Ins} {hs : List ℕ}
    (h : checkG L D H J tq Pl S h0 w0 litF prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0)
    (hlit : ∀ r a v, prog[r]? = some (.lit a) → litF (mkCx L D H J tq Pl S h0 w0) r a = some v →
      ∃ p, Iv (mkCx L D H J tq Pl S h0 w0) v p ∧ eval3 x q 1 p = litVal x q (h0 : K) (w0 : K) a) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv := by
  simp only [checkG, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hL, hD⟩, hH⟩, hJ⟩, hPl⟩, hw⟩ := h
  have hD0 : 0 < D := by omega
  rw [litOKF_eq] at hPl
  have hG : Good (mkCx L D H J tq Pl S h0 w0) Pl :=
    ⟨hL, hD, hH, hJ, rfl, evB_list L D H [[Pl]],
      by show PB D (litBndF D [[[Pl]]]) _; rw [litBndF_eq]; exact PB_lit hD0 hPl _ (by simp),
      by show 0 ≤ (litBndF D [[[Pl]]]).M; rw [litBndF_eq]; exact litM_nonneg _⟩
  have hP : eval3 x q 1 (listToPoly3 [[Pl]]) = 0 := by
    rw [eval3_listToPoly3]; simp [evL3, evL2, hx]
  obtain ⟨ps, _, hr⟩ := walkV_sound hG (eval3 x q 1) hP (litVal x q (h0 : K) (w0 : K)) _ prog hs
    [] [] 0 0 [] [] SInv_nil rfl (fun i => by simpa using Iv_default _)
    (fun k a v hk hv => hlit k a v hk (by simpa using hv)) hw
  refine ⟨fun r => eval3 x q 1 (ps.getD r 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro r a hra
    simpa [RelT] using hr r _ hra
  · intro r i j hra hi hj
    have := hr r _ hra
    simp only [RelT, List.length_nil, Nat.zero_add, List.nil_append] at this
    exact this hi hj
  · intro r i j hra hi hj
    have := hr r _ hra
    simp only [RelT, List.length_nil, Nat.zero_add, List.nil_append] at this
    exact this hi hj
  · intro r i j dq dh dt M hra hi hj
    have := hr r _ hra
    simp only [RelT, List.length_nil, Nat.zero_add, List.nil_append] at this
    exact this hi hj
  · intro r i hra hi
    have := hr r _ hra
    simp only [RelT, List.length_nil, Nat.zero_add, List.nil_append] at this
    exact this hi

/-- **Soundness of a node run** (list-based literals). -/
theorem checkN_sound {L D H J tq : ℕ} {Pl S : List ℤ} {h0 w0 : ℤ} {prog : List Ins} {hs : List ℕ}
    (h : checkN L D H J tq Pl S h0 w0 prog hs = true)
    {K : Type*} [CommRing K] (x q : K) (hx : evL1 x Pl = 0) :
    ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv := by
  have h' := h
  simp only [checkN, checkG, Bool.and_eq_true, decide_eq_true_eq] at h'
  refine checkG_sound h x q hx fun r a v _ hv => ?_
  exact ⟨_, litV_sound (by have := h'.1.1.1.1.2; show 0 < D; omega) hv, specRows_val x q h0 w0 a⟩

end GC
end Saari.EqualMass
