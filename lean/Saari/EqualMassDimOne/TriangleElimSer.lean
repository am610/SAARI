import Saari.EqualMassDimOne.TriangleElimIndepCert

/-!
# Equal-Mass, dimension one: determinants modulo `(p, X^N)` on packed truncated series

The reduction of a weighted Sylvester determinant at a root modulo `p` is a polynomial of degree
`< N` over `ZMod p`; it is therefore determined by its class in `(ZMod p)[X] / (X^N)`.  In that
ring the pivots of a Gaussian elimination can be chosen to be units (nonzero constant term), so
no fraction-free arithmetic over `ℤ` is needed: every entry is one natural number with `N` slots
of `w` bits holding residues modulo `p`.  Each multiply-accumulate `a + f·r` is one integer
multiplication, a slotwise Barrett reduction and three mask tests (`mac`); soundness is the
Kronecker uniqueness lemma.  `dchkS_sound` has the same conclusion as `DetI.detI_sound`.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace Ser
open RP ElimDet Cert

/-- Strict evaluation of a natural number (pattern matching forces the kernel to normalise). -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by
  cases n <;> rfl

/-- Parameters and precomputed masks. -/
structure Cx where
  p : ℕ
  w : ℕ
  N : ℕ
  s : ℕ
  m : ℕ
  tG : ℕ
  tq : ℕ
  it : ℕ
  sm : ℕ
  wN : ℕ
  LM : ℕ
  MG : ℕ
  MQ : ℕ
  C2 : ℕ
  C1 : ℕ

def mkCx (p w N s tG tq it sm : ℕ) : Cx where
  p := p
  w := w
  N := N
  s := s
  m := (2 ^ s + p - 1) / p
  tG := tG
  tq := tq
  it := it
  sm := sm
  wN := w * N
  LM := 2 ^ (w * N) - 1
  MG := (2 ^ tG - 1) * gs w N
  MQ := (2 ^ tq - 1) * gs w N
  C2 := p * (2 * gs w N + sm)
  C1 := p * gs w N + 2 + p * sm

def Cx.force {α : Type} (c : Cx) (k : Cx → α) : α :=
  forceN c.p fun p => forceN c.w fun w => forceN c.N fun N => forceN c.s fun s =>
  forceN c.m fun m => forceN c.tG fun tG => forceN c.tq fun tq =>
  forceN c.it fun it => forceN c.sm fun sm => forceN c.wN fun wN => forceN c.LM fun LM => forceN c.MG fun MG =>
  forceN c.MQ fun MQ => forceN c.C2 fun C2 => forceN c.C1 fun C1 =>
  k ⟨p, w, N, s, m, tG, tq, it, sm, wN, LM, MG, MQ, C2, C1⟩

@[simp] lemma Cx.force_eq {α : Type} (c : Cx) (k : Cx → α) : c.force k = k c := by
  simp [Cx.force]

/-! ## Packed arithmetic -/

section Ops
variable (c : Cx)

/-- Multiply-accumulate: slotwise residues of the truncation of `a + f · r`, certified by the
Barrett quotient `Q` (`E + p Q = lo + p z`).  With `sl = true` the digit `0` of a nonzero result
carries the salt `p · (lo % sm)`: the kernel hashes a numeral by its low limb, and many numbers
with equal low limbs make its caches quadratic. -/
def macB (sl : Bool) (a f r : ℕ) : Option ℕ :=
  forceN (a + f * r) fun T =>
  forceN (T &&& c.LM) fun lo =>
  forceN (((lo * c.m) >>> c.s) &&& c.MQ) fun Q =>
  forceN (c.p * Q) fun pQ =>
  forceN (bif sl then (bif Nat.beq pQ lo then 0 else lo % c.sm) else 0) fun z =>
  forceN (lo + c.p * z) fun lz =>
  forceN ((lz - pQ) &&& c.MG) fun E =>
  bif Nat.beq (E + pQ) lz && Nat.beq (z &&& c.MG) z then some E else none

abbrev mac (a f r : ℕ) : Option ℕ := macB c true a f r

/-- `mac` skipping a zero multiplier. -/
def macz (a f r : ℕ) : Option ℕ := bif Nat.beq r 0 then some a else mac c a f r

/-- Unchecked truncated reduced product. -/
def mulU (msk x y : ℕ) : ℕ :=
  forceN ((x * y) &&& msk) fun lo =>
    lo + c.p * (lo % c.sm) - c.p * (((lo * c.m) >>> c.s) &&& c.MQ)

/-- Newton iteration for the inverse of a unit series (unchecked). -/
def invL (piv : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, nk, x =>
    forceN (2 * nk) fun n2 =>
    forceN ((2 ^ (c.w * n2) - 1) &&& c.LM) fun msk =>
    forceN (mulU c msk (piv &&& msk) x) fun y =>
    forceN (mulU c msk x ((c.C1 - y) &&& msk)) fun x' => invL piv k n2 x'

def invS (piv : ℕ) : ℕ := invL c piv c.it 1 ((piv % 2 ^ c.w) ^ (c.p - 2) % c.p) &&& c.LM

/-! ## Elimination -/

def scaleRow (ninv : ℕ) : List ℕ → Option (List ℕ)
  | [] => some []
  | x :: xs =>
    match macz c 0 ninv x with
    | none => none
    | some y =>
      match scaleRow ninv xs with
      | none => none
      | some ys => some (y :: ys)

def updRow (f : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], [] => some []
  | a :: as, rn :: rns =>
    match macz c a f rn with
    | none => none
    | some y =>
      match updRow f as rns with
      | none => none
      | some ys => some (y :: ys)
  | [], _ :: _ => none
  | _ :: _, [] => none

def updRows (Rn : List ℕ) : List (List ℕ) → Option (List (List ℕ))
  | [] => some []
  | row :: rest =>
    match row with
    | [] => none
    | f :: as =>
      match (bif Nat.beq f 0 then some as else updRow c f as Rn) with
      | none => none
      | some ys =>
        match updRows Rn rest with
        | none => none
        | some zs => some (ys :: zs)

/-- One elimination step with the pivot row `r`: the pivot and the reduced rows. -/
def step (r : ℕ) (rows : List (List ℕ)) : Option (ℕ × List (List ℕ)) :=
  match rows.getD r [] with
  | [] => none
  | piv :: R =>
    forceN (invS c piv) fun inv =>
    forceN (c.C2 - inv) fun ninv =>
    bif (match macB c false 0 piv inv with
        | none => false
        | some e => Nat.beq e 1) && Nat.beq (ninv + inv) c.C2 && Nat.beq (ninv &&& c.MG) ninv &&
        Nat.beq (inv &&& c.MG) inv
    then
      match scaleRow c ninv R with
      | none => none
      | some Rn =>
        match updRows c Rn (rows.eraseIdx r) with
        | none => none
        | some rows' => some (piv, rows')
    else none

/-- Elimination along the pivot hints: sign and product of the pivots. -/
def elim : List ℕ → List (List ℕ) → ℕ → Bool → Option (Bool × ℕ)
  | [], rows, acc, par =>
    match rows with
    | [] => some (par, acc)
    | _ :: _ => none
  | r :: hs, rows, acc, par =>
    match step c r rows with
    | none => none
    | some (piv, rows') =>
      match mac c 0 acc piv with
      | none => none
      | some acc' => elim hs rows' acc' (xor par (decide (r % 2 = 1)))

/-! ## The matrix -/

def packN (w : ℕ) : List ℤ → ℕ
  | [] => 0
  | x :: xs => x.toNat + 2 ^ w * packN w xs

/-- A digit list as a packed number (digits in `[0, 2^tG]`, at most `N` of them), salted. -/
def packL (l : List ℤ) : Option ℕ :=
  forceN (packN c.w l) fun V =>
  forceN (V + c.p * (V % c.sm)) fun V' =>
  bif (l.all fun x => match x with
        | Int.ofNat n => Nat.ble n (2 ^ c.tG)
        | Int.negSucc _ => false) && Nat.beq (V &&& c.MG) V && Nat.beq (V' &&& c.MG) V' &&
      Nat.beq ((V % c.sm) &&& c.MG) (V % c.sm)
  then some V' else none

def optList {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs =>
    match optList xs with
    | none => none
    | some ys => some (x :: ys)

/-- Powers `x, x s, …, x s^k`. -/
def pwL (s : ℕ) : ℕ → ℕ → Option (List ℕ)
  | 0, x => some [x]
  | k + 1, x =>
    match mac c 0 x s with
    | none => none
    | some y =>
      match pwL s k y with
      | none => none
      | some ys => some (x :: ys)

/-- `x · ∏_{i<n} s_i ^ (e i)` from the power tables. -/
def monS (T : List (List ℕ)) (e : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | i + 1, x =>
    match monS T e i x with
    | none => none
    | some y =>
      bif Nat.beq (e i) 0 then some y
      else
        match (T.getD i [])[e i]? with
        | none => none
        | some t => mac c 0 y t

end Ops

section Chk
variable (W : WT) (c : Cx) (rot : ℕ) (eM : ℕ → ℕ) (af ag sb : ℕ → List ℤ)

def entS (T : List (List ℕ)) (A G : List ℕ) (a b : ℕ) : Option ℕ :=
  match sidx W.m W.n a b with
  | none => some 0
  | some (isg, k) =>
    match (bif isg then G else A)[k]? with
    | none => none
    | some x => monS c T (W.sl isg k a b) W.N x

def matS (T : List (List ℕ)) (A G : List ℕ) : Option (List (List ℕ)) :=
  optList ((List.range (W.m + W.n)).map fun a =>
    optList ((List.range (W.m + W.n)).map fun b =>
      entS W c T A G ((a + rot) % (W.m + W.n)) ((b + rot) % (W.m + W.n))))

def tabS : Option (List (List ℕ)) :=
  optList ((List.range W.N).map fun i =>
    match packL c (sb i) with
    | none => none
    | some s => pwL c s (eM i) 1)

/-- Numeric side conditions. -/
def Cx.num : Bool :=
  decide (0 < c.w) && decide (c.tG ≤ c.w) && decide (c.tq ≤ c.w) && decide (0 < c.N) &&
  decide (2 * (2 ^ c.tG + c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tG +
    (2 ^ c.tG + c.p * 2 ^ c.tq)) < 2 ^ c.w) &&
  Nat.beq (1 &&& c.MG) 1 && Nat.beq ((2 * gs c.w c.N + c.sm) &&& c.MQ) (2 * gs c.w c.N + c.sm)

/-- The determinant check at one root on truncated series. -/
def dchkC (hints : List ℕ) (cop : List ℤ) : Bool :=
  c.num && decide (rot < W.m + W.n) && decide (cop.length ≤ c.N) &&
  (match tabS W c eM sb with
   | none => false
   | some T =>
     match optList ((List.range (W.m + 1)).map fun k => packL c (af k)),
       optList ((List.range (W.n + 1)).map fun k => packL c (ag k)) with
     | some A, some G =>
       (match matS W c rot T A G with
        | none => false
        | some M =>
          match elim c hints M 1 false with
          | none => false
          | some (par, D) =>
            forceN (bif par then c.C2 - D else D) fun D' =>
            (bif par then Nat.beq (D' + D) c.C2 && Nat.beq (D' &&& c.MG) D' else true) &&
              digitsModEq c.p (ud c.w 0 c.N D') cop)
     | _, _ => false)

/-- The determinant check with parameters `(p, w, N, s, tG, tq, it, sm)`. -/
def dchkS (p w N s tG tq it sm : ℕ) (hints : List ℕ) (cop : List ℤ) : Bool :=
  (mkCx p w N s tG tq it sm).force fun c => dchkC W c rot eM af ag sb hints cop

end Chk

/-! ## Semantics -/

section Sem
variable (c : Cx)

/-- `V` has `N` slots of `w` bits, each below `2^t`. -/
def Gd (t V : ℕ) : Prop := V &&& ((2 ^ t - 1) * gs c.w c.N) = V

/-- The digit polynomial of a packed number. -/
noncomputable def lp (V : ℕ) : ℤ[X] := listToPolyInt (ud c.w 0 c.N V)

/-- Truncated series over `ZMod p`. -/
abbrev A : Type := (ZMod c.p)[X] ⧸ Ideal.span {(X : (ZMod c.p)[X]) ^ c.N}

/-- Reduction modulo `(p, X^N)`. -/
noncomputable def red : ℤ[X] →+* A c :=
  (Ideal.Quotient.mk _).comp (mapRingHom (Int.castRingHom (ZMod c.p)))

/-- The truncated series of a packed number. -/
noncomputable def val (V : ℕ) : A c := red c (lp c V)

lemma red_C_p (q : ℤ[X]) : red c (C (c.p : ℤ) * q) = 0 := by
  simp [red]

lemma red_dvd {P : ℤ[X]} (h : (X : ℤ[X]) ^ c.N ∣ P) : red c P = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp only [red, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_pow,
    Polynomial.map_X, map_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]

/-- Structural and numeric facts about the context. -/
structure Cx.OK : Prop where
  hw : 0 < c.w
  hG : c.tG ≤ c.w
  hq : c.tq ≤ c.w
  hN : 0 < c.N
  hnum : 2 * (2 ^ c.tG + c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tG +
    (2 ^ c.tG + c.p * 2 ^ c.tq)) < 2 ^ c.w
  h1 : Gd c c.tG 1
  hQc : Gd c c.tq (2 * gs c.w c.N + c.sm)
  wN : c.wN = c.w * c.N
  LM : c.LM = 2 ^ (c.w * c.N) - 1
  MG : c.MG = (2 ^ c.tG - 1) * gs c.w c.N
  MQ : c.MQ = (2 ^ c.tq - 1) * gs c.w c.N
  C2 : c.C2 = c.p * (2 * gs c.w c.N + c.sm)

lemma mkCx_ok (p w N s tG tq it sm : ℕ) (h : (mkCx p w N s tG tq it sm).num = true) :
    (mkCx p w N s tG tq it sm).OK := by
  simp only [Cx.num, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, rfl, rfl, rfl, rfl,
    rfl⟩

lemma coeff_listToPolyInt_nonneg : ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) →
    ∀ i, 0 ≤ (listToPolyInt l).coeff i
  | [], _, i => by simp [listToPolyInt]
  | x :: xs, h, i => by
    have ih := coeff_listToPolyInt_nonneg xs (fun y hy => h y (by simp [hy]))
    cases i with
    | zero => simpa [listToPolyInt] using h x (by simp)
    | succ i =>
      rw [listToPolyInt, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact ih i

variable {c}

lemma gd_zero (t : ℕ) : Gd c t 0 := Nat.zero_and _

lemma lp_spec {t V : ℕ} (hw : 0 < c.w) (ht : t ≤ c.w) (h : Gd c t V) :
    (∀ i, 0 ≤ (lp c V).coeff i) ∧ PolyCoeffBound ((2 ^ t : ℕ) : ℤ) (lp c V) ∧
      PolyDegLt c.N (lp c V) ∧ (lp c V).eval (Bq c.w) = (V : ℤ) := by
  obtain ⟨hb, he⟩ := ud_spec hw ht 0 c.N V h
  have hb' : ∀ x ∈ ud c.w 0 c.N V, 0 ≤ x ∧ x ≤ ((2 ^ t : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hb x hx
    have h3 : ((2 ^ t - 1 : ℕ) : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le _ _
    constructor <;> linarith
  refine ⟨coeff_listToPolyInt_nonneg _ fun x hx => (hb' x hx).1, ?_,
    polyDegLt_listToPolyInt _ (le_of_eq (length_ud _ _ _ _)), ?_⟩
  · refine polyCoeffBound_listToPolyInt (Int.natCast_nonneg _) _ (List.all_eq_true.mpr fun x hx => ?_)
    rw [decide_eq_true_eq, abs_le]
    obtain ⟨h1, h2⟩ := hb' x hx
    constructor <;> linarith [Int.natCast_nonneg (2 ^ t)]
  · rw [lp, eval_listToPolyInt, he]; ring

/-- Kronecker uniqueness against the digit polynomial. -/
lemma lp_eq {t V : ℕ} (hw : 0 < c.w) (ht : t ≤ c.w) (h : Gd c t V) {P : ℤ[X]} {M : ℤ}
    (hM : 0 ≤ M) (hb : PolyCoeffBound M P) (hev : P.eval (Bq c.w) = (V : ℤ))
    (hnum : 2 * (((2 ^ t : ℕ) : ℤ) + M) < Bq c.w) : lp c V = P := by
  obtain ⟨-, h2, -, h4⟩ := lp_spec hw ht h
  exact polyInt_eq_of_kronecker (Int.natCast_nonneg _) hM hnum h2 hb (by rw [h4, hev])

end Sem

/-! ## Truncation of a polynomial with digit coefficients -/

lemma geom_lt {B : ℤ} (a : ℕ → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B - 1) (hB : 0 < B) :
    ∀ N : ℕ, 0 ≤ ∑ i ∈ Finset.range N, a i * B ^ i ∧ ∑ i ∈ Finset.range N, a i * B ^ i ≤ B ^ N - 1
  | 0 => by simp
  | N + 1 => by
    obtain ⟨h1, h2⟩ := geom_lt a ha hB N
    rw [Finset.sum_range_succ]
    have hp : 0 < B ^ N := pow_pos hB N
    obtain ⟨a1, a2⟩ := ha N
    constructor
    · positivity
    · rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right a2 hp.le]

/-- The low part of a polynomial with coefficients in `[0, B)`. -/
lemma trunc_spec {B : ℤ} (hB : 0 < B) (P : ℤ[X]) (hP : ∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ B - 1)
    (N : ℕ) : ∃ Q : ℤ[X], (X : ℤ[X]) ^ N ∣ P - Q ∧ (∀ i, |Q.coeff i| ≤ |P.coeff i|) ∧
      Q.eval B = P.eval B % B ^ N := by
  refine ⟨∑ i ∈ Finset.range N, C (P.coeff i) * X ^ i, ?_, ?_, ?_⟩
  · rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [hbd.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hd) h
  · intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hi : i < N
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · rw [Finset.sum_eq_zero]
      · simp
      · intro b hb
        have : i ≠ b := by
          rintro rfl; exact hi (Finset.mem_range.mp hb)
        simp [this]
  · have e1 : (∑ i ∈ Finset.range N, C (P.coeff i) * X ^ i).eval B =
        ∑ i ∈ Finset.range N, P.coeff i * B ^ i := by
      rw [eval_finsetSum]; simp
    have e2 : P.eval B = ∑ i ∈ Finset.range (N + (P.natDegree + 1)), P.coeff i * B ^ i :=
      eval_eq_sum_range' (by omega) B
    rw [e1, e2, Finset.sum_range_add]
    have e3 : ∑ x ∈ Finset.range (P.natDegree + 1), P.coeff (N + x) * B ^ (N + x) =
        B ^ N * ∑ x ∈ Finset.range (P.natDegree + 1), P.coeff (N + x) * B ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]; ring
    obtain ⟨g1, g2⟩ := geom_lt (fun i => P.coeff i) hP hB N
    rw [e3, Int.add_mul_emod_self_left, Int.emod_eq_of_lt g1 (by linarith)]

/-! ## Soundness of the packed operations -/

section Sound
variable {c : Cx} (ok : c.OK)
include ok

lemma val_zero : val c 0 = 0 := by
  have h : lp c 0 = 0 := lp_eq ok.hw ok.hG (gd_zero _) (le_refl 0) (polyCoeffBound_zero (le_refl 0))
    (by simp) (by
      have := ok.hnum
      have h2 : (2 : ℤ) * ((2 ^ c.tG : ℕ) : ℤ) < Bq c.w := by
        unfold Bq; push_cast; exact_mod_cast (by omega : 2 * 2 ^ c.tG < 2 ^ c.w)
      linarith)
  rw [val, h, map_zero]

lemma val_one : val c 1 = 1 := by
  have h : lp c 1 = 1 := lp_eq ok.hw ok.hG ok.h1 zero_le_one
    (by
      intro i
      rw [coeff_one]
      split_ifs <;> simp) (by simp) (by
      have := ok.hnum
      have h1 : (1 : ℕ) ≤ 2 ^ c.tG := Nat.one_le_two_pow
      have h2 : (2 : ℤ) * (((2 ^ c.tG : ℕ) : ℤ) + 1) < Bq c.w := by
        unfold Bq; push_cast; exact_mod_cast (by omega : 2 * (2 ^ c.tG + 1) < 2 ^ c.w)
      linarith)
  rw [val, h, map_one]

/-- `x + y = p · Q` with digitwise bounded `Q`: the series are opposite. -/
lemma val_neg_of_add {x y Q : ℕ} (hx : Gd c c.tG x) (hy : Gd c c.tG y) (hQ : Gd c c.tq Q)
    (h : x + y = c.p * Q) : val c x = - val c y := by
  obtain ⟨-, x2, -, x4⟩ := lp_spec ok.hw ok.hG hx
  obtain ⟨-, y2, -, y4⟩ := lp_spec ok.hw ok.hG hy
  obtain ⟨-, q2, -, q4⟩ := lp_spec ok.hw ok.hq hQ
  have hq2 : PolyCoeffBound ((c.p : ℤ) * ((2 ^ c.tq : ℕ) : ℤ)) (C (c.p : ℤ) * lp c Q) := by
    intro i
    rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (q2 i) (Int.natCast_nonneg _)
  have key : lp c x + lp c y = C (c.p : ℤ) * lp c Q := by
    refine polyInt_eq_of_kronecker (B := Bq c.w) (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) ?_ (polyCoeffBound_add x2 y2) hq2 ?_
    · have := ok.hnum
      unfold Bq
      push_cast
      have h3 : 2 * (2 ^ c.tG + 2 ^ c.tG + c.p * 2 ^ c.tq) < 2 ^ c.w := by
        have : 0 ≤ c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tG := Nat.zero_le _
        omega
      exact_mod_cast h3
    · rw [eval_add, eval_mul, eval_C, x4, y4, q4]
      exact_mod_cast h
  have h2 := congrArg (red c) key
  rw [map_add, red_C_p] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- **Soundness of the multiply-accumulate.** -/
theorem macB_sound {sl : Bool} {a f r E : ℕ} (h : macB c sl a f r = some E)
    (ha : Gd c c.tG a) (hf : Gd c c.tG f) (hr : Gd c c.tG r) :
    Gd c c.tG E ∧ val c E = val c a + val c f * val c r := by
  simp only [macB, forceN_eq] at h
  set T := a + f * r with hT
  set lo := T &&& c.LM with hlo
  set Q := ((lo * c.m) >>> c.s) &&& c.MQ with hQ
  set z := (bif sl then (bif Nat.beq (c.p * Q) lo then 0 else lo % c.sm) else 0) with hz
  set E' := (lo + c.p * z - c.p * Q) &&& c.MG with hE'
  cases hb : (Nat.beq (E' + c.p * Q) (lo + c.p * z) && Nat.beq (z &&& c.MG) z) with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hb
    obtain ⟨heq, hzg⟩ := hb
    have heq := Nat.eq_of_beq_eq_true heq
    have hzg := Nat.eq_of_beq_eq_true hzg
    have gE : Gd c c.tG E' := by
      unfold Gd; rw [← ok.MG, hE', Nat.and_assoc, Nat.and_self]
    have gQ : Gd c c.tq Q := by
      unfold Gd; rw [← ok.MQ, hQ, Nat.and_assoc, Nat.and_self]
    have gz : Gd c c.tG z := by unfold Gd; rw [← ok.MG]; exact hzg
    refine ⟨gE, ?_⟩
    obtain ⟨a1, a2, -, a4⟩ := lp_spec ok.hw ok.hG ha
    obtain ⟨f1, f2, f3, f4⟩ := lp_spec ok.hw ok.hG hf
    obtain ⟨r1, r2, -, r4⟩ := lp_spec ok.hw ok.hG hr
    obtain ⟨-, e2, -, e4⟩ := lp_spec ok.hw ok.hG gE
    obtain ⟨-, q2, -, q4⟩ := lp_spec ok.hw ok.hq gQ
    obtain ⟨-, z2, -, z4⟩ := lp_spec ok.hw ok.hG gz
    have hG0 : (0 : ℤ) ≤ ((2 ^ c.tG : ℕ) : ℤ) := Int.natCast_nonneg _
    -- the product polynomial
    set P := lp c a + lp c f * lp c r with hP
    have hPb : PolyCoeffBound (((2 ^ c.tG : ℕ) : ℤ) +
        (c.N : ℤ) * ((2 ^ c.tG : ℕ) : ℤ) * ((2 ^ c.tG : ℕ) : ℤ)) P :=
      polyCoeffBound_add a2 (polyCoeffBound_mul f3 f2 r2 hG0 hG0)
    have hPn : ∀ i, 0 ≤ P.coeff i := by
      intro i
      rw [hP, coeff_add, coeff_mul]
      exact add_nonneg (a1 i) (Finset.sum_nonneg fun x _ => mul_nonneg (f1 _) (r1 _))
    have hBpos : (0 : ℤ) < Bq c.w := by unfold Bq; positivity
    have hnum := ok.hnum
    have hPB : ∀ i, 0 ≤ P.coeff i ∧ P.coeff i ≤ Bq c.w - 1 := by
      intro i
      refine ⟨hPn i, ?_⟩
      have h1 := (abs_le.mp (hPb i)).2
      have h2 : ((2 ^ c.tG : ℕ) : ℤ) + (c.N : ℤ) * ((2 ^ c.tG : ℕ) : ℤ) * ((2 ^ c.tG : ℕ) : ℤ) <
          Bq c.w := by
        unfold Bq
        have : 2 ^ c.tG + c.N * 2 ^ c.tG * 2 ^ c.tG < 2 ^ c.w := by
          have : 0 ≤ c.p * 2 ^ c.tG + (2 ^ c.tG + c.p * 2 ^ c.tq) := Nat.zero_le _
          omega
        exact_mod_cast this
      linarith
    obtain ⟨Pl, d1, d2, d3⟩ := trunc_spec hBpos P hPB c.N
    have hPe : P.eval (Bq c.w) = (T : ℤ) := by
      rw [hP, eval_add, eval_mul, a4, f4, r4, hT]; push_cast; ring
    have hlo' : (lo : ℤ) = (T : ℤ) % (Bq c.w) ^ c.N := by
      rw [hlo, ok.LM, Nat.and_two_pow_sub_one_eq_mod]
      unfold Bq
      push_cast
      rw [pow_mul]
    have hPl : Pl.eval (Bq c.w) = (lo : ℤ) := by rw [d3, hPe, hlo']
    have hPlb : PolyCoeffBound (((2 ^ c.tG : ℕ) : ℤ) +
        (c.N : ℤ) * ((2 ^ c.tG : ℕ) : ℤ) * ((2 ^ c.tG : ℕ) : ℤ)) Pl :=
      fun i => (d2 i).trans (hPb i)
    have hcm : ∀ {t V : ℕ}, PolyCoeffBound ((2 ^ t : ℕ) : ℤ) (lp c V) →
        PolyCoeffBound ((c.p : ℤ) * ((2 ^ t : ℕ) : ℤ)) (C (c.p : ℤ) * lp c V) := by
      intro t V hV i
      rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hV i) (Int.natCast_nonneg _)
    have key : Pl + C (c.p : ℤ) * lp c z = lp c E' + C (c.p : ℤ) * lp c Q := by
      refine polyInt_eq_of_kronecker (B := Bq c.w) ?_ ?_ ?_ (polyCoeffBound_add hPlb (hcm z2))
        (polyCoeffBound_add e2 (hcm q2)) ?_
      · positivity
      · positivity
      · unfold Bq
        have : 2 * (2 ^ c.tG + c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tG +
            (2 ^ c.tG + c.p * 2 ^ c.tq)) < 2 ^ c.w := hnum
        exact_mod_cast this
      · rw [eval_add, eval_add, eval_mul, eval_mul, eval_C, hPl, z4, e4, q4]
        exact_mod_cast heq.symm
    have h2 := congrArg (red c) key
    rw [map_add, map_add, red_C_p, red_C_p, add_zero, add_zero] at h2
    have h3 : red c P = red c Pl := by
      have := red_dvd c d1
      rwa [map_sub, sub_eq_zero] at this
    show red c (lp c E') = red c (lp c a) + red c (lp c f) * red c (lp c r)
    rw [← h2, ← h3, hP, map_add, map_mul]

lemma macz_sound {a f r E : ℕ} (h : macz c a f r = some E)
    (ha : Gd c c.tG a) (hf : Gd c c.tG f) (hr : Gd c c.tG r) :
    Gd c c.tG E ∧ val c E = val c a + val c f * val c r := by
  unfold macz at h
  cases hb : Nat.beq r 0 with
  | false => rw [hb] at h; exact macB_sound ok h ha hf hr
  | true =>
    rw [hb] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    have : r = 0 := Nat.eq_of_beq_eq_true hb
    subst this
    exact ⟨ha, by rw [val_zero ok, mul_zero, add_zero]⟩

end Sound

/-! ## One pivot step of a determinant -/

/-- Elimination with a unit pivot in row `r` of the first column. -/
theorem det_pivot {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r : Fin (n + 1)) (inv : R) (hinv : M r 0 * inv = 1) (B : Matrix (Fin n) (Fin n) R)
    (hB : ∀ i j, B i j = M (r.succAbove i) j.succ - M (r.succAbove i) 0 * (inv * M r j.succ)) :
    M.det = (-1) ^ (r : ℕ) * M r 0 * B.det := by
  set M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix r.cycleRange.symm id with hM'
  have h0 : ∀ j, M' 0 j = M r j := fun j => by simp [hM']
  have hs : ∀ i j, M' i.succ j = M (r.succAbove i) j := fun i j => by simp [hM']
  have hstep := det_bareiss_step M' (M r 0 • B) 1 (by
    intro i j
    rw [h0, hs, hs, h0, Matrix.smul_apply, hB, smul_eq_mul]
    linear_combination (-(M (r.succAbove i) 0 * M r j.succ)) * hinv)
  rw [h0, Matrix.det_smul, Fintype.card_fin, one_pow, mul_one] at hstep
  have hpn : M r 0 ^ n * inv ^ n = 1 := by rw [← mul_pow, hinv, one_pow]
  have h1 : M'.det = M r 0 * B.det := by
    calc M'.det = M'.det * M r 0 ^ n * inv ^ n := by rw [mul_assoc, hpn, mul_one]
      _ = M r 0 * B.det * (M r 0 ^ n * inv ^ n) := by rw [hstep]; ring
      _ = M r 0 * B.det := by rw [hpn, mul_one]
  have h2 : M'.det = (-1) ^ (r : ℕ) * M.det := by
    rw [hM', Matrix.det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    push_cast
    ring
  have h3 : ((-1 : R) ^ (r : ℕ)) * ((-1) ^ (r : ℕ)) = 1 := by
    rw [← mul_pow]; simp
  calc M.det = (-1) ^ (r : ℕ) * ((-1) ^ (r : ℕ) * M.det) := by rw [← mul_assoc, h3, one_mul]
    _ = (-1) ^ (r : ℕ) * M r 0 * B.det := by rw [← h2, h1]; ring

/-! ## Soundness of the elimination -/

section Elim
variable {c : Cx} (ok : c.OK)

/-- All entries are admissible. -/
def RowsGd (c : Cx) (rows : List (List ℕ)) : Prop := ∀ row ∈ rows, ∀ x ∈ row, Gd c c.tG x

/-- The matrix of truncated series of a list of rows. -/
noncomputable def toM (c : Cx) (n : ℕ) (rows : List (List ℕ)) : Matrix (Fin n) (Fin n) (A c) :=
  Matrix.of fun i j => val c ((rows.getD i []).getD j 0)

lemma gd_getD {l : List ℕ} (h : ∀ x ∈ l, Gd c c.tG x) (j : ℕ) : Gd c c.tG (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact gd_zero _
  | some x => exact h x (List.mem_of_getElem? hj)

lemma rows_getD {rows : List (List ℕ)} (h : RowsGd c rows) (i : ℕ) :
    ∀ x ∈ rows.getD i [], Gd c c.tG x := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : rows[i]? with
  | none => simp
  | some row => exact h row (List.mem_of_getElem? hi)

include ok

lemma scaleRow_sound {ninv : ℕ} (hn : Gd c c.tG ninv) : ∀ (R Rn : List ℕ),
    scaleRow c ninv R = some Rn → (∀ x ∈ R, Gd c c.tG x) →
      (∀ x ∈ Rn, Gd c c.tG x) ∧ ∀ j, val c (Rn.getD j 0) = val c ninv * val c (R.getD j 0)
  | [], Rn, h, _ => by
    simp only [scaleRow, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun j => by simp [val_zero ok]⟩
  | x :: xs, Rn, h, hR => by
    simp only [scaleRow] at h
    cases hm : macz c 0 ninv x with
    | none => rw [hm] at h; simp at h
    | some y =>
      rw [hm] at h
      cases hs : scaleRow c ninv xs with
      | none => rw [hs] at h; simp at h
      | some ys =>
        rw [hs] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨g1, g2⟩ := macz_sound ok hm (gd_zero _) hn (hR x (by simp))
        obtain ⟨i1, i2⟩ := scaleRow_sound hn xs ys hs (fun z hz => hR z (by simp [hz]))
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact g1
          · exact i1 z hz
        · intro j
          cases j with
          | zero => simpa [val_zero ok] using g2
          | succ j => simpa using i2 j

lemma updRow_sound {f : ℕ} (hf : Gd c c.tG f) : ∀ (as rns ys : List ℕ),
    updRow c f as rns = some ys → (∀ x ∈ as, Gd c c.tG x) → (∀ x ∈ rns, Gd c c.tG x) →
      (∀ x ∈ ys, Gd c c.tG x) ∧
        ∀ j, val c (ys.getD j 0) = val c (as.getD j 0) + val c f * val c (rns.getD j 0)
  | [], [], ys, h, _, _ => by
    simp only [updRow, Option.some.injEq] at h
    subst h
    exact ⟨by simp, fun j => by simp [val_zero ok]⟩
  | a :: as, rn :: rns, ys, h, hA, hR => by
    simp only [updRow] at h
    cases hm : macz c a f rn with
    | none => rw [hm] at h; simp at h
    | some y =>
      rw [hm] at h
      cases hs : updRow c f as rns with
      | none => rw [hs] at h; simp at h
      | some zs =>
        rw [hs] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨g1, g2⟩ := macz_sound ok hm (hA a (by simp)) hf (hR rn (by simp))
        obtain ⟨i1, i2⟩ := updRow_sound hf as rns zs hs (fun z hz => hA z (by simp [hz]))
          (fun z hz => hR z (by simp [hz]))
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact g1
          · exact i1 z hz
        · intro j
          cases j with
          | zero => simpa using g2
          | succ j => simpa using i2 j
  | [], _ :: _, ys, h, _, _ => by simp [updRow] at h
  | _ :: _, [], ys, h, _, _ => by simp [updRow] at h

lemma updRows_sound {Rn : List ℕ} (hRn : ∀ x ∈ Rn, Gd c c.tG x) : ∀ (rest zs : List (List ℕ)),
    updRows c Rn rest = some zs → RowsGd c rest →
      zs.length = rest.length ∧ RowsGd c zs ∧
        ∀ i j, val c ((zs.getD i []).getD j 0) =
          val c ((rest.getD i []).getD (j + 1) 0) +
            val c ((rest.getD i []).getD 0 0) * val c (Rn.getD j 0)
  | [], zs, h, _ => by
    simp only [updRows, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by intro row hrow; simp at hrow, fun i j => by simp [val_zero ok]⟩
  | row :: rest, zs, h, hG => by
    cases row with
    | nil => simp [updRows] at h
    | cons f as =>
      simp only [updRows] at h
      have hfa : ∀ x ∈ f :: as, Gd c c.tG x := hG _ (by simp)
      have hf : Gd c c.tG f := hfa f (by simp)
      have has : ∀ x ∈ as, Gd c c.tG x := fun x hx => hfa x (by simp [hx])
      cases hu : (bif Nat.beq f 0 then some as else updRow c f as Rn) with
      | none => rw [hu] at h; simp at h
      | some ys =>
        rw [hu] at h
        cases hs : updRows c Rn rest with
        | none => rw [hs] at h; simp at h
        | some ws =>
          rw [hs] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨i1, i2, i3⟩ := updRows_sound hRn rest ws hs (fun r hr => hG r (by simp [hr]))
          have hys : (∀ x ∈ ys, Gd c c.tG x) ∧
              ∀ j, val c (ys.getD j 0) = val c (as.getD j 0) + val c f * val c (Rn.getD j 0) := by
            cases hb : Nat.beq f 0 with
            | true =>
              rw [hb] at hu
              simp only [Bool.cond_true, Option.some.injEq] at hu
              subst hu
              have : f = 0 := Nat.eq_of_beq_eq_true hb
              subst this
              exact ⟨has, fun j => by rw [val_zero ok, zero_mul, add_zero]⟩
            | false =>
              rw [hb] at hu
              exact updRow_sound ok hf as Rn ys hu has hRn
          refine ⟨by simp [i1], ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hys.1
            · exact i2 r hr
          · intro i j
            cases i with
            | zero => simpa using hys.2 j
            | succ i => simpa using i3 i j

/-- **One elimination step.** -/
theorem step_sound {n r piv : ℕ} {rows rows' : List (List ℕ)} (hlen : rows.length = n + 1)
    (hG : RowsGd c rows) (h : step c r rows = some (piv, rows')) :
    rows'.length = n ∧ RowsGd c rows' ∧ Gd c c.tG piv ∧
      (toM c (n + 1) rows).det = (-1) ^ r * val c piv * (toM c n rows').det := by
  unfold step at h
  cases hrow : rows.getD r [] with
  | nil => rw [hrow] at h; simp at h
  | cons piv0 R =>
    rw [hrow] at h
    simp only [forceN_eq] at h
    have hr : r < n + 1 := by
      by_contra hcon
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hrow
      exact absurd hrow (by simp)
    set inv := invS c piv0 with hinv
    set ninv := c.C2 - inv with hninv
    cases hb : ((match macB c false 0 piv0 inv with
        | none => false
        | some e => Nat.beq e 1) && Nat.beq (ninv + inv) c.C2 && Nat.beq (ninv &&& c.MG) ninv &&
        Nat.beq (inv &&& c.MG) inv) with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb] at h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hb
      have hb2 := Nat.eq_of_beq_eq_true hb2
      have gninv : Gd c c.tG ninv := by
        unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true hb3
      have ginv : Gd c c.tG inv := by
        unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true hb4
      have gprow : ∀ x ∈ piv0 :: R, Gd c c.tG x := by
        have := rows_getD hG r
        rwa [hrow] at this
      have gpiv : Gd c c.tG piv0 := gprow _ (by simp)
      have gR : ∀ x ∈ R, Gd c c.tG x := fun x hx => gprow x (by simp [hx])
      have hpi : val c piv0 * val c inv = 1 := by
        cases hm : macB c false 0 piv0 inv with
        | none => rw [hm] at hb1; simp at hb1
        | some e =>
          rw [hm] at hb1
          have he : e = 1 := Nat.eq_of_beq_eq_true hb1
          subst he
          have := (macB_sound ok hm (gd_zero _) gpiv ginv).2
          rw [val_one ok, val_zero ok, zero_add] at this
          exact this.symm
      have hneg : val c ninv = - val c inv :=
        val_neg_of_add ok gninv ginv ok.hQc (by rw [hb2, ok.C2])
      cases hsc : scaleRow c ninv R with
      | none => rw [hsc] at h; simp at h
      | some Rn =>
        rw [hsc] at h
        simp only at h
        cases hup : updRows c Rn (rows.eraseIdx r) with
        | none => rw [hup] at h; simp at h
        | some rws =>
          rw [hup] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s1, s2⟩ := scaleRow_sound ok gninv R Rn hsc gR
          have hGe : RowsGd c (rows.eraseIdx r) := fun row hrow' x hx =>
            hG row (List.mem_of_mem_eraseIdx hrow') x hx
          obtain ⟨u1, u2, u3⟩ := updRows_sound ok s1 (rows.eraseIdx r) rws hup hGe
          have hel : (rows.eraseIdx r).length = n := by
            rw [List.length_eraseIdx, ite_eq_left (by omega)]; omega
          refine ⟨by rw [u1, hel], u2, gpiv, ?_⟩
          have herase : ∀ i : Fin n, (rows.eraseIdx r).getD i [] =
              rows.getD ((⟨r, hr⟩ : Fin (n + 1)).succAbove i) [] := by
            intro i
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
            by_cases hi : (i : ℕ) < r
            · rw [ite_eq_left hi, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hi)]
              rfl
            · rw [ite_eq_right hi, Fin.succAbove_of_le_castSucc _ _ (by
                simpa [Fin.le_def] using Nat.le_of_not_lt hi)]
              rfl
          have hdet := det_pivot (toM c (n + 1) rows) ⟨r, hr⟩ (val c inv) (by
              simp only [toM, Matrix.of_apply, hrow]
              simpa using hpi) (toM c n rws) (by
              intro i j
              simp only [toM, Matrix.of_apply, hrow]
              rw [u3 i j, herase i, s2 j, hneg]
              simp only [Fin.val_succ, Fin.val_zero, List.getD_cons_succ]
              ring)
          rw [hdet]
          simp only [toM, Matrix.of_apply, hrow]
          simp

/-- Sign of a parity bit. -/
def sg (R : Type*) [Ring R] (b : Bool) : R := bif b then -1 else 1

omit ok in
lemma sg_xor (R : Type*) [Ring R] (b : Bool) (r : ℕ) :
    sg R (xor b (decide (r % 2 = 1))) = sg R b * (-1) ^ r := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> cases b <;> simp [sg, h]

/-- **Soundness of the elimination**: sign and product of the pivots. -/
theorem elim_sound : ∀ (hints : List ℕ) (rows : List (List ℕ)) (acc : ℕ) (par : Bool)
    (res : Bool × ℕ) (n : ℕ), rows.length = n → RowsGd c rows → Gd c c.tG acc →
    elim c hints rows acc par = some res →
      Gd c c.tG res.2 ∧
        sg (A c) par * val c acc * (toM c n rows).det = sg (A c) res.1 * val c res.2
  | [], rows, acc, par, res, n, hn, _, ha, h => by
    cases rows with
    | cons x xs => simp [elim] at h
    | nil =>
      simp only [elim, Option.some.injEq] at h
      subst h
      simp only [List.length_nil] at hn
      subst hn
      exact ⟨ha, by simp⟩
  | r :: hs, rows, acc, par, res, n, hn, hG, ha, h => by
    simp only [elim] at h
    cases hst : step c r rows with
    | none => rw [hst] at h; simp at h
    | some pr =>
      obtain ⟨piv, rows'⟩ := pr
      rw [hst] at h
      simp only at h
      cases hm : mac c 0 acc piv with
      | none => rw [hm] at h; simp at h
      | some acc' =>
        rw [hm] at h
        simp only at h
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
          cases n with
          | zero =>
            have : rows = [] := List.length_eq_zero_iff.mp hn
            subst this
            simp [step] at hst
          | succ m => exact ⟨m, rfl⟩
        obtain ⟨t1, t2, t3, t4⟩ := step_sound ok hn hG hst
        obtain ⟨a1, a2⟩ := macB_sound ok hm (gd_zero _) ha t3
        obtain ⟨e1, e2⟩ := elim_sound hs rows' acc' _ res m t1 t2 a1 h
        refine ⟨e1, ?_⟩
        rw [← e2, sg_xor, a2, val_zero ok, zero_add, t4]
        ring

end Elim

/-! ## Soundness of the matrix build -/

lemma optList_eq {α : Type} : ∀ (l : List (Option α)) (ys : List α),
    optList l = some ys → l = ys.map some
  | [], ys, h => by
    simp only [optList, Option.some.injEq] at h
    subst h
    rfl
  | none :: _, ys, h => by simp [optList] at h
  | some x :: xs, ys, h => by
    simp only [optList] at h
    cases hs : optList xs with
    | none => rw [hs] at h; simp at h
    | some zs =>
      rw [hs] at h
      simp only [Option.some.injEq] at h
      subst h
      simp [optList_eq xs zs hs]

lemma optList_range {α : Type} {f : ℕ → Option α} {n : ℕ} {ys : List α}
    (h : optList ((List.range n).map f) = some ys) :
    ys.length = n ∧ ∀ i x, ys[i]? = some x → i < n ∧ f i = some x := by
  have e := optList_eq _ _ h
  have hl : ys.length = n := by simpa using (congrArg List.length e).symm
  refine ⟨hl, fun i x hx => ?_⟩
  have hi : i < n := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    omega
  refine ⟨hi, ?_⟩
  have := congrArg (fun l => l[i]?) e
  simp only [List.getElem?_map, List.getElem?_range hi, hx, Option.map_some] at this
  exact Option.some.inj this

lemma packN_eq (w : ℕ) : ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) →
    ((packN w l : ℕ) : ℤ) = evalListInt (Bq w) l
  | [], _ => rfl
  | x :: xs, h => by
    have ih := packN_eq w xs (fun y hy => h y (by simp [hy]))
    simp only [packN, evalListInt, Nat.cast_add, Nat.cast_mul, ih,
      Int.toNat_of_nonneg (h x (by simp))]
    rfl

section Build
variable {c : Cx} (ok : c.OK)
include ok

theorem packL_sound {l : List ℤ} {V : ℕ} (h : packL c l = some V) :
    Gd c c.tG V ∧ val c V = red c (listToPolyInt l) := by
  simp only [packL, forceN_eq] at h
  set V0 := packN c.w l with hV0
  set z := V0 % c.sm with hz
  cases hb : ((l.all fun x => match x with
        | Int.ofNat n => Nat.ble n (2 ^ c.tG)
        | Int.negSucc _ => false) && Nat.beq (V0 &&& c.MG) V0 &&
      Nat.beq ((V0 + c.p * z) &&& c.MG) (V0 + c.p * z) && Nat.beq (z &&& c.MG) z) with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨hall, h0⟩, h1⟩, h2⟩ := hb
    have g0 : Gd c c.tG V0 := by unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true h0
    have g1 : Gd c c.tG (V0 + c.p * z) := by
      unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true h1
    have gz : Gd c c.tG z := by unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true h2
    have hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ ((2 ^ c.tG : ℕ) : ℤ) := by
      intro x hx
      have := List.all_eq_true.mp hall x hx
      cases x with
      | ofNat n =>
        have hn : n ≤ 2 ^ c.tG := Nat.le_of_ble_eq_true this
        exact ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr hn⟩
      | negSucc n => simp at this
    have hnum := ok.hnum
    have hG0 : (0 : ℤ) ≤ ((2 ^ c.tG : ℕ) : ℤ) := Int.natCast_nonneg _
    have e0 : lp c V0 = listToPolyInt l := by
      refine lp_eq ok.hw ok.hG g0 hG0 (polyCoeffBound_listToPolyInt hG0 _
        (List.all_eq_true.mpr fun x hx => ?_)) ?_ ?_
      · rw [decide_eq_true_eq, abs_le]
        obtain ⟨a1, a2⟩ := hl x hx
        constructor <;> linarith
      · rw [eval_listToPolyInt, hV0, packN_eq _ _ fun x hx => (hl x hx).1]
      · unfold Bq
        have : 2 * (2 ^ c.tG + 2 ^ c.tG) < 2 ^ c.w := by
          have : 0 ≤ c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tG + c.p * 2 ^ c.tq := Nat.zero_le _
          omega
        exact_mod_cast this
    obtain ⟨-, v2, -, v4⟩ := lp_spec ok.hw ok.hG g0
    obtain ⟨-, z2, -, z4⟩ := lp_spec ok.hw ok.hG gz
    have e1 : lp c (V0 + c.p * z) = lp c V0 + C (c.p : ℤ) * lp c z := by
      refine lp_eq ok.hw ok.hG g1 (M := ((2 ^ c.tG : ℕ) : ℤ) + (c.p : ℤ) * ((2 ^ c.tG : ℕ) : ℤ))
        (by positivity) (polyCoeffBound_add v2 ?_) ?_ ?_
      · intro i
        rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (z2 i) (Int.natCast_nonneg _)
      · rw [eval_add, eval_mul, eval_C, v4, z4]; push_cast; ring
      · unfold Bq
        have : 2 * (2 ^ c.tG + (2 ^ c.tG + c.p * 2 ^ c.tG)) < 2 ^ c.w := by
          have : 0 ≤ c.N * 2 ^ c.tG * 2 ^ c.tG + c.p * 2 ^ c.tq := Nat.zero_le _
          omega
        exact_mod_cast this
    refine ⟨g1, ?_⟩
    rw [val, e1, map_add, red_C_p, add_zero, e0]

lemma pwL_sound {s : ℕ} (hs : Gd c c.tG s) : ∀ (k x : ℕ) (ys : List ℕ),
    pwL c s k x = some ys → Gd c c.tG x →
      ∀ e t, ys[e]? = some t → Gd c c.tG t ∧ val c t = val c x * val c s ^ e
  | 0, x, ys, h, hx => by
    simp only [pwL, Option.some.injEq] at h
    subst h
    intro e t ht
    cases e with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact ⟨hx, by simp⟩
    | succ e => simp at ht
  | k + 1, x, ys, h, hx => by
    simp only [pwL] at h
    cases hm : mac c 0 x s with
    | none => rw [hm] at h; simp at h
    | some y =>
      rw [hm] at h
      simp only at h
      cases hp : pwL c s k y with
      | none => rw [hp] at h; simp at h
      | some zs =>
        rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨g1, g2⟩ := macB_sound ok hm (gd_zero _) hx hs
        intro e t ht
        cases e with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
          subst ht
          exact ⟨hx, by simp⟩
        | succ e =>
          simp only [List.getElem?_cons_succ] at ht
          obtain ⟨i1, i2⟩ := pwL_sound hs k y zs hp g1 e t ht
          refine ⟨i1, ?_⟩
          rw [i2, g2, val_zero ok, zero_add, pow_succ]
          ring

lemma monS_sound {T : List (List ℕ)} {σ : ℕ → A c} {e : ℕ → ℕ} {n : ℕ}
    (hT : ∀ i < n, ∀ k t, (T.getD i [])[k]? = some t → Gd c c.tG t ∧ val c t = σ i ^ k) :
    ∀ m, m ≤ n → ∀ x y, monS c T e m x = some y → Gd c c.tG x →
      Gd c c.tG y ∧ val c y = val c x * monC σ e m
  | 0, _, x, y, h, hx => by
    simp only [monS, Option.some.injEq] at h
    subst h
    exact ⟨hx, by simp [monC]⟩
  | m + 1, hm, x, y, h, hx => by
    simp only [monS] at h
    cases hr : monS c T e m x with
    | none => rw [hr] at h; simp at h
    | some y0 =>
      rw [hr] at h
      simp only at h
      obtain ⟨i1, i2⟩ := monS_sound hT m (Nat.le_of_succ_le hm) x y0 hr hx
      cases hb : Nat.beq (e m) 0 with
      | true =>
        rw [hb] at h
        simp only [Bool.cond_true, Option.some.injEq] at h
        subst h
        have : e m = 0 := Nat.eq_of_beq_eq_true hb
        exact ⟨i1, by rw [monC, this, pow_zero, mul_one, i2]⟩
      | false =>
        rw [hb] at h
        simp only [Bool.cond_false] at h
        cases ht : (T.getD m [])[e m]? with
        | none => rw [ht] at h; simp at h
        | some t =>
          rw [ht] at h
          simp only at h
          obtain ⟨t1, t2⟩ := hT m hm _ t ht
          obtain ⟨g1, g2⟩ := macB_sound ok h (gd_zero _) i1 t1
          refine ⟨g1, ?_⟩
          rw [g2, val_zero ok, zero_add, i2, t2, monC]
          ring

end Build

section Main
variable {W : WT} {rot : ℕ} {eM : ℕ → ℕ} {af ag sb : ℕ → List ℤ}

/-- Reduction of the weighted Sylvester determinant from the check, for a well-formed context. -/
theorem dchkC_sound {R : Type*} [CommRing R] {c : Cx} (ok : c.OK) (ψ : R →+* (ZMod c.p)[X])
    (Af Ag sf : ℕ → R)
    (hAf : ∀ k ≤ W.m, ψ (Af k) = (listToPolyInt (af k)).map (Int.castRingHom (ZMod c.p)))
    (hAg : ∀ k ≤ W.n, ψ (Ag k) = (listToPolyInt (ag k)).map (Int.castRingHom (ZMod c.p)))
    (hS : ∀ i < W.N, ψ (sf i) = (listToPolyInt (sb i)).map (Int.castRingHom (ZMod c.p)))
    (hints : List ℕ) (cop : List ℤ)
    (hdeg : (ψ (wmat W Af Ag sf).det).degree < (c.N : WithBot ℕ))
    (hc : dchkC W c rot eM af ag sb hints cop = true) :
    ψ (wmat W Af Ag sf).det = (listToPolyInt cop).map (Int.castRingHom (ZMod c.p)) := by
  unfold dchkC at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hnum, hrot⟩, hlen⟩, hc⟩ := hc
  cases hT : tabS W c eM sb with
  | none => rw [hT] at hc; simp at hc
  | some T =>
  rw [hT] at hc
  simp only at hc
  cases hA : optList ((List.range (W.m + 1)).map fun k => packL c (af k)) with
  | none => rw [hA] at hc; simp at hc
  | some A' =>
  cases hG : optList ((List.range (W.n + 1)).map fun k => packL c (ag k)) with
  | none => rw [hA, hG] at hc; simp at hc
  | some G' =>
  rw [hA, hG] at hc
  simp only at hc
  cases hM : matS W c rot T A' G' with
  | none => rw [hM] at hc; simp at hc
  | some M =>
  rw [hM] at hc
  simp only at hc
  cases hE : elim c hints M 1 false with
  | none => rw [hE] at hc; simp at hc
  | some res =>
  obtain ⟨par, D⟩ := res
  rw [hE] at hc
  simp only [forceN_eq, Bool.and_eq_true] at hc
  obtain ⟨hneg, hdig⟩ := hc
  -- the reduction homomorphism
  let φ : R →+* A c := (Ideal.Quotient.mk _).comp ψ
  have hφ : ∀ (x : R) (l : List ℤ), ψ x = (listToPolyInt l).map (Int.castRingHom (ZMod c.p)) →
      φ x = red c (listToPolyInt l) := by
    intro x l hx
    show Ideal.Quotient.mk _ (ψ x) = _
    rw [hx]
    rfl
  -- tables
  have hTab : ∀ i < W.N, ∀ k t, (T.getD i [])[k]? = some t →
      Gd c c.tG t ∧ val c t = φ (sf i) ^ k := by
    intro i hi k t ht
    obtain ⟨tl, tr⟩ := optList_range hT
    have hi' : i < T.length := by omega
    have hget : T[i]? = some (T.getD i []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    obtain ⟨-, hx⟩ := tr i _ hget
    cases hp : packL c (sb i) with
    | none => rw [hp] at hx; simp at hx
    | some sv =>
      rw [hp] at hx
      simp only at hx
      obtain ⟨g1, g2⟩ := packL_sound ok hp
      obtain ⟨q1, q2⟩ := pwL_sound ok g1 _ _ _ hx ok.h1 k t ht
      exact ⟨q1, by rw [q2, val_one ok, one_mul, g2, hφ _ _ (hS i hi)]⟩
  have hAs : ∀ k x, A'[k]? = some x → k ≤ W.m ∧ Gd c c.tG x ∧
      val c x = red c (listToPolyInt (af k)) := by
    intro k x hx
    obtain ⟨hk, hp⟩ := (optList_range hA).2 k x hx
    obtain ⟨g1, g2⟩ := packL_sound ok hp
    exact ⟨Nat.lt_succ_iff.mp hk, g1, g2⟩
  have hGs : ∀ k x, G'[k]? = some x → k ≤ W.n ∧ Gd c c.tG x ∧
      val c x = red c (listToPolyInt (ag k)) := by
    intro k x hx
    obtain ⟨hk, hp⟩ := (optList_range hG).2 k x hx
    obtain ⟨g1, g2⟩ := packL_sound ok hp
    exact ⟨Nat.lt_succ_iff.mp hk, g1, g2⟩
  -- entries
  have hEnt : ∀ a b x, entS W c T A' G' a b = some x → Gd c c.tG x ∧
      val c x = (match sidx W.m W.n a b with
        | none => 0
        | some (isg, k) => (bif isg then φ (Ag k) else φ (Af k)) *
            monC (fun i => φ (sf i)) (W.sl isg k a b) W.N) := by
    intro a b x hx
    unfold entS at hx
    cases hsx : sidx W.m W.n a b with
    | none =>
      rw [hsx] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨gd_zero _, val_zero ok⟩
    | some pr =>
      obtain ⟨isg, k⟩ := pr
      rw [hsx] at hx
      simp only at hx
      cases hk : (bif isg then G' else A')[k]? with
      | none => rw [hk] at hx; simp at hx
      | some x0 =>
        rw [hk] at hx
        simp only at hx
        have h0 : Gd c c.tG x0 ∧ val c x0 = (bif isg then φ (Ag k) else φ (Af k)) := by
          cases isg with
          | false =>
            obtain ⟨k1, k2, k3⟩ := hAs k x0 hk
            exact ⟨k2, by rw [k3]; exact (hφ _ _ (hAf k k1)).symm⟩
          | true =>
            obtain ⟨k1, k2, k3⟩ := hGs k x0 hk
            exact ⟨k2, by rw [k3]; exact (hφ _ _ (hAg k k1)).symm⟩
        obtain ⟨m1, m2⟩ := monS_sound ok hTab W.N le_rfl x0 x hx h0.1
        exact ⟨m1, by rw [m2, h0.2]⟩
  -- the matrix
  have hNN : 0 < W.m + W.n := by omega
  obtain ⟨ml, mr⟩ := optList_range hM
  have hrowS : ∀ a0 < W.m + W.n, ∀ b0 < W.m + W.n,
      entS W c T A' G' ((a0 + rot) % (W.m + W.n)) ((b0 + rot) % (W.m + W.n)) =
        some ((M.getD a0 []).getD b0 0) := by
    intro a0 ha0 b0 hb0
    have hget : M[a0]? = some (M.getD a0 []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨-, hrow⟩ := mr a0 _ hget
    obtain ⟨rl, rr⟩ := optList_range hrow
    have hget2 : (M.getD a0 [])[b0]? = some ((M.getD a0 []).getD b0 0) := by
      rw [List.getD_eq_getElem?_getD (l := M.getD a0 []), List.getElem?_eq_getElem (by omega)]; rfl
    exact (rr b0 _ hget2).2
  have hRows : RowsGd c M := by
    intro row hrow x hx
    obtain ⟨a0, ha0, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨-, hr⟩ := mr a0 M[a0] (List.getElem?_eq_getElem ha0)
    obtain ⟨b0, hb0, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨-, he⟩ := (optList_range hr).2 b0 _ (List.getElem?_eq_getElem hb0)
    exact (hEnt _ _ _ he).1
  -- the rotation
  let ef : Fin (W.m + W.n) → Fin (W.m + W.n) := fun a =>
    ⟨(a.1 + rot) % (W.m + W.n), Nat.mod_lt _ hNN⟩
  have einj : Function.Injective ef := by
    intro a b hab
    have h1 : (a.1 + rot) % (W.m + W.n) = (b.1 + rot) % (W.m + W.n) := congrArg Fin.val hab
    have h2 : a.1 ≡ b.1 [MOD (W.m + W.n)] := Nat.ModEq.add_right_cancel' rot h1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 a.2 b.2)
  let e : Fin (W.m + W.n) ≃ Fin (W.m + W.n) :=
    Equiv.ofBijective ef (Finite.injective_iff_bijective.mp einj)
  have hMat : toM c (W.m + W.n) M =
      (wmat W (fun k => φ (Af k)) (fun k => φ (Ag k)) (fun i => φ (sf i))).submatrix e e := by
    ext a b
    have h1 := (hEnt _ _ _ (hrowS a.1 a.2 b.1 b.2)).2
    show val c ((M.getD a.1 []).getD b.1 0) = _
    rw [h1]
    rfl
  have hdetM : (toM c (W.m + W.n) M).det = φ (wmat W Af Ag sf).det := by
    rw [hMat, Matrix.det_submatrix_equiv_self, map_det_wmat]
  -- the elimination
  obtain ⟨gD, hD⟩ := elim_sound ok hints M 1 false (par, D) (W.m + W.n) ml hRows ok.h1 hE
  simp only [sg, Bool.cond_false, one_mul, val_one ok] at hD
  set D' := (bif par then c.C2 - D else D) with hD'
  have hval : val c D' = φ (wmat W Af Ag sf).det := by
    rw [← hdetM, hD]
    cases par with
    | false => simp [hD']
    | true =>
      simp only [Bool.cond_true, Bool.and_eq_true] at hneg hD' ⊢
      have gD' : Gd c c.tG D' := by
        unfold Gd; rw [← ok.MG]; exact Nat.eq_of_beq_eq_true hneg.2
      rw [val_neg_of_add ok gD' gD ok.hQc (by rw [Nat.eq_of_beq_eq_true hneg.1, ok.C2])]
      ring
  have hcop : val c D' = Ideal.Quotient.mk _
      ((listToPolyInt cop).map (Int.castRingHom (ZMod c.p))) := by
    show Ideal.Quotient.mk _ ((lp c D').map (Int.castRingHom (ZMod c.p))) = _
    rw [lp, map_listToPolyInt_of_digitsModEq c.p _ _ hdig]
  have hmem : ψ (wmat W Af Ag sf).det - (listToPolyInt cop).map (Int.castRingHom (ZMod c.p)) ∈
      Ideal.span {(X : (ZMod c.p)[X]) ^ c.N} := by
    rw [← Ideal.Quotient.eq]
    exact hval.symm.trans hcop
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at hmem
  have hd2 : ((listToPolyInt cop).map (Int.castRingHom (ZMod c.p))).degree < (c.N : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_map, polyDegLt_listToPolyInt cop hlen i hi, map_zero]
  have hd3 := (degree_sub_le (ψ (wmat W Af Ag sf).det)
    ((listToPolyInt cop).map (Int.castRingHom (ZMod c.p)))).trans_lt (max_lt hdeg hd2)
  rw [degree_lt_iff_coeff_zero] at hd3
  refine sub_eq_zero.mp (Polynomial.ext fun i => ?_)
  rw [coeff_zero]
  by_cases hi : i < c.N
  · exact hmem i hi
  · exact hd3 i (Nat.le_of_not_lt hi)

/-- **Reduction of the weighted Sylvester determinant** at a root, from the check on truncated
series (same conclusion as `DetI.detI_sound`; the degree bound replaces the Hadamard bound). -/
theorem dchkS_sound {R : Type*} [CommRing R] {p w N s tG tq it sm : ℕ} (ψ : R →+* (ZMod p)[X])
    (Af Ag sf : ℕ → R)
    (hAf : ∀ k ≤ W.m, ψ (Af k) = (listToPolyInt (af k)).map (Int.castRingHom (ZMod p)))
    (hAg : ∀ k ≤ W.n, ψ (Ag k) = (listToPolyInt (ag k)).map (Int.castRingHom (ZMod p)))
    (hS : ∀ i < W.N, ψ (sf i) = (listToPolyInt (sb i)).map (Int.castRingHom (ZMod p)))
    (hints : List ℕ) (cop : List ℤ)
    (hdeg : (ψ (wmat W Af Ag sf).det).degree < (N : WithBot ℕ))
    (hc : dchkS W rot eM af ag sb p w N s tG tq it sm hints cop = true) :
    ψ (wmat W Af Ag sf).det = (listToPolyInt cop).map (Int.castRingHom (ZMod p)) := by
  simp only [dchkS, Cx.force_eq] at hc
  have hnum : (mkCx p w N s tG tq it sm).num = true := by
    unfold dchkC at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1.1
  exact dchkC_sound (c := mkCx p w N s tG tq it sm) (mkCx_ok _ _ _ _ _ _ _ _ hnum) ψ Af Ag sf
    hAf hAg hS hints cop hdeg hc

end Main

end Ser
end Elim
end Saari.EqualMass
