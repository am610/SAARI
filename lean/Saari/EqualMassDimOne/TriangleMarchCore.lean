import Saari.EqualMassDimOne.TriangleRPCheck

/-!
# Equal-Mass: generic glue for march programs over `R_P[q,h,w]` (`0 sorry`)

Generic (atom-type independent) layer between the straight-line program checker
`RP.check_sound` and a family of polynomial relations among "atoms" (the march quantities):

* `Trace`: the register values `kv` of a checked program satisfy the instruction relations;
* `rb`: symbolic read-back of a register as a sum of products of leaf registers;
* `PE`: polynomial expressions with integer coefficients over atoms, `ev`;
* `testOK`/`test_sound`: a zero-tested register whose read-back is the cleared form of a relation
  proves the relation for the fraction environment `b ↦ kv (num b) / mval (dexp b)`;
* `agree_steps`: two environments satisfying a triangular list of relations agree;
* `compile`: the (untrusted) program generator; `marchOK`/`march_sound`: the combined check.
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace RP

/-! ## Evaluation of literals in a ring -/

section EvalLit
variable {K : Type*} [CommRing K]

def evL1 (q : K) : List ℤ → K
  | [] => 0
  | c :: cs => (c : K) + q * evL1 q cs

def evL2 (q h : K) : List (List ℤ) → K
  | [] => 0
  | r :: rs => evL1 q r + h * evL2 q h rs

def evL3 (q h w : K) : List (List (List ℤ)) → K
  | [] => 0
  | r :: rs => evL2 q h r + w * evL3 q h w rs

/-- Value of a literal at `α = x` and the point `(q, h, w)`. -/
def litVal (x q h w : K) (a : Lit) : K := lev x (a.map (evL3 q h w))

lemma eval₂_listToPolyInt_evL1 (q : K) (as : List ℤ) :
    (listToPolyInt as).eval₂ (Int.castRingHom K) q = evL1 q as := by
  induction as with
  | nil => simp [listToPolyInt, evL1]
  | cons c cs ih =>
    rw [listToPolyInt, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, ih, evL1, eq_intCast]

lemma eval₂_listToPolyInt2_evL2 (q h : K) (rows : List (List ℤ)) :
    (listToPolyInt2 rows).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) h =
      evL2 q h rows := by
  induction rows with
  | nil => simp [listToPolyInt2, evL2]
  | cons r rs ih =>
    simp only [listToPolyInt2, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, ih, evL2, Polynomial.coe_eval₂RingHom, eval₂_listToPolyInt_evL1]

lemma eval3_listToPoly3 (q h w : K) (rows : List (List (List ℤ))) :
    eval3 q h w (listToPoly3 rows) = evL3 q h w rows := by
  induction rows with
  | nil => simp [listToPoly3, evL3]
  | cons r rs ih =>
    simp only [eval3, Polynomial.coe_eval₂RingHom] at ih ⊢
    simp only [listToPoly3, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, ih, evL3, Polynomial.coe_eval₂RingHom, eval₂_listToPolyInt2_evL2]

end EvalLit

/-! ## Traces -/

/-- The relations satisfied by the register values of a checked program. -/
structure Trace {K : Type*} [CommRing K] (x q h w : K) (prog : List Ins) (kv : ℕ → K) : Prop where
  hlit : ∀ r a, prog[r]? = some (.lit a) → kv r = litVal x q h w a
  hadd : ∀ r i j, prog[r]? = some (.add i j) → i < r → j < r → kv r = kv i + kv j
  hmul : ∀ r i j, prog[r]? = some (.mul i j) → i < r → j < r → kv r = kv i * kv j
  hdiv : ∀ r i j dq dh dt M, prog[r]? = some (.div i j dq dh dt M) → i < r → j < r →
    kv j * kv r = kv i
  hzero : ∀ r i, prog[r]? = some (.zero i) → i < r → kv i = 0

theorem trace_of_check {P : List ℤ} {L D H J : ℕ} {atoms : List AtomD} {prog : List Ins}
    (hc : check P L D H J atoms prog = true) {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    Trace x q h w prog (val x (eval3 q h w) (semRun P L D H J atoms prog)) := by
  have key := check_sound hc x q h w hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r a hr
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := key r hlt
    rw [heq] at h1
    simp only [RelAt] at h1
    rw [h1, litVal, List.map_map]
    congr 1
    refine List.map_congr_left fun rows _ => ?_
    exact eval3_listToPoly3 q h w rows
  · intro r i j hr hi hj
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := key r hlt
    rw [heq] at h1
    simpa only [RelAt, valR, hi, hj, ↓reduceIte] using h1
  · intro r i j hr hi hj
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := key r hlt
    rw [heq] at h1
    simpa only [RelAt, valR, hi, hj, ↓reduceIte] using h1
  · intro r i j dq dh dt M hr hi hj
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := key r hlt
    rw [heq] at h1
    simpa only [RelAt, valR, hi, hj, ↓reduceIte] using h1
  · intro r i hr hi
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := key r hlt
    rw [heq] at h1
    simpa only [RelAt, valR, hi, ↓reduceIte] using h1

/-! ## Indexed lookup -/

def mkIdx (prog : List Ins) : List (List Ins) :=
  (List.range (prog.length / 128 + 1)).map fun k => prog.drop (128 * k)

def lookI (idx : List (List Ins)) (r : ℕ) : Option Ins :=
  match idx[r / 128]? with
  | some t => t[r % 128]?
  | none => none

lemma lookI_mkIdx (prog : List Ins) (r : ℕ) (ins : Ins)
    (h : lookI (mkIdx prog) r = some ins) : prog[r]? = some ins := by
  unfold lookI mkIdx at h
  rw [List.getElem?_map] at h
  cases hk : (List.range (prog.length / 128 + 1))[r / 128]? with
  | none => rw [hk] at h; simp at h
  | some k =>
    rw [hk] at h
    have hk' : k = r / 128 := by
      have := List.getElem?_eq_some_iff.mp hk
      obtain ⟨_, h2⟩ := this
      simpa using h2.symm
    simp only [Option.map_some, List.getElem?_drop] at h
    rw [hk', Nat.div_add_mod] at h
    exact h

/-! ## Read-back -/

def isOne : Option Ins → Bool
  | some (.lit a) => decide (a = [[[[1]]]])
  | _ => false

def isIntLit (c : ℤ) : Option Ins → Bool
  | some (.lit a) => decide (a = [[[[c]]]])
  | _ => false

/-- Read a register back as a sum of products of leaf registers. -/
def rb (look : ℕ → Option Ins) (one : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, r => [[r]]
  | f + 1, r =>
    match look r with
    | some (.add i j) => if i < r ∧ j < r then rb look one f i ++ rb look one f j else [[r]]
    | some (.mul i j) =>
      if i < r ∧ j < r then
        (rb look one f i).flatMap (fun s => (rb look one f j).map (fun t => s ++ t))
      else [[r]]
    | some (.div i j _ _ _ _) => if i < r ∧ j < r ∧ j = one ∧ isOne (look j) = true then rb look one f i
      else [[r]]
    | _ => [[r]]

section SOP
variable {K : Type*} [CommRing K]

def sopVal (kv : ℕ → K) (s : List (List ℕ)) : K := (s.map fun m => (m.map kv).prod).sum

lemma sopVal_single (kv : ℕ → K) (r : ℕ) : sopVal kv [[r]] = kv r := by simp [sopVal]

lemma sopVal_append (kv : ℕ → K) (s t : List (List ℕ)) :
    sopVal kv (s ++ t) = sopVal kv s + sopVal kv t := by simp [sopVal]

lemma sopVal_cross (kv : ℕ → K) (s t : List (List ℕ)) :
    sopVal kv (s.flatMap (fun a => t.map (fun b => a ++ b))) = sopVal kv s * sopVal kv t := by
  induction s with
  | nil => simp [sopVal]
  | cons a as ih =>
    rw [List.flatMap_cons, sopVal_append, ih]
    have h1 : sopVal kv (t.map (fun b => a ++ b)) = (a.map kv).prod * sopVal kv t := by
      simp only [sopVal, List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      simp
    rw [h1]
    simp only [sopVal, List.map_cons, List.sum_cons]
    ring

lemma litVal_int (x q h w : K) (c : ℤ) : litVal x q h w [[[[c]]]] = (c : K) := by
  simp [litVal, lev, evL3, evL2, evL1]

lemma kv_of_isIntLit {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv)
    {look : ℕ → Option Ins} (hlook : ∀ r ins, look r = some ins → prog[r]? = some ins)
    {c : ℤ} {r : ℕ} (h : isIntLit c (look r) = true) : kv r = (c : K) := by
  cases hl : look r with
  | none => rw [hl] at h; simp [isIntLit] at h
  | some ins =>
    rw [hl] at h
    cases ins with
    | lit a =>
      simp only [isIntLit, decide_eq_true_eq] at h
      rw [T.hlit r a (hlook r _ hl), h, litVal_int]
    | _ => simp [isIntLit] at h

theorem rb_sound {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv)
    {look : ℕ → Option Ins} (hlook : ∀ r ins, look r = some ins → prog[r]? = some ins)
    (one : ℕ) : ∀ (f r : ℕ), sopVal kv (rb look one f r) = kv r
  | 0, r => sopVal_single kv r
  | f + 1, r => by
    unfold rb
    cases hl : look r with
    | none => exact sopVal_single kv r
    | some ins =>
      cases ins with
      | add i j =>
        simp only
        split_ifs with hij
        · rw [sopVal_append, rb_sound T hlook one f i, rb_sound T hlook one f j]
          exact (T.hadd r i j (hlook r _ hl) hij.1 hij.2).symm
        · exact sopVal_single kv r
      | mul i j =>
        simp only
        split_ifs with hij
        · rw [sopVal_cross, rb_sound T hlook one f i, rb_sound T hlook one f j]
          exact (T.hmul r i j (hlook r _ hl) hij.1 hij.2).symm
        · exact sopVal_single kv r
      | div i j dq dh dt M =>
        simp only
        split_ifs with hij
        · rw [rb_sound T hlook one f i]
          have h1 := T.hdiv r i j dq dh dt M (hlook r _ hl) hij.1 hij.2.1
          have h2 : kv j = 1 := by
            have := kv_of_isIntLit T hlook (c := 1) (r := j) (by simpa [isOne, isIntLit] using hij.2.2.2)
            simpa using this
          rw [h2, one_mul] at h1
          exact h1.symm
        · exact sopVal_single kv r
      | lit a => exact sopVal_single kv r
      | atom k => exact sopVal_single kv r
      | sub i j => exact sopVal_single kv r
      | zero i => exact sopVal_single kv r

end SOP

/-! ## Monomials in the factor registers -/

def monReg : List ℕ → List ℕ → List ℕ
  | f :: fs, k :: ks => List.replicate k f ++ monReg fs ks
  | _, _ => []

def vadd : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | [], bs => bs
  | a :: as, [] => a :: as

section MVal
variable {K : Type*} [CommRing K]

def mval (kv : ℕ → K) : List ℕ → List ℕ → K
  | f :: fs, k :: ks => kv f ^ k * mval kv fs ks
  | _, _ => 1

lemma prod_monReg (kv : ℕ → K) : ∀ (fac v : List ℕ),
    ((monReg fac v).map kv).prod = mval kv fac v
  | [], _ => by simp [monReg, mval]
  | _ :: _, [] => by simp [monReg, mval]
  | f :: fs, k :: ks => by
    simp only [monReg, mval, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, prod_monReg kv fs ks]

lemma mval_vadd (kv : ℕ → K) : ∀ (fac v u : List ℕ),
    mval kv fac (vadd v u) = mval kv fac v * mval kv fac u
  | [], _, _ => by simp [mval]
  | f :: fs, [], u => by simp [vadd, mval]
  | f :: fs, a :: as, [] => by simp [vadd, mval]
  | f :: fs, a :: as, b :: bs => by
    simp only [vadd, mval, mval_vadd kv fs as bs, pow_add]; ring

lemma mval_ne_zero [NoZeroDivisors K] [Nontrivial K] (kv : ℕ → K) :
    ∀ (fac v : List ℕ), (∀ f ∈ fac, kv f ≠ 0) → mval kv fac v ≠ 0
  | [], _, _ => by simp [mval]
  | _ :: _, [], _ => by simp [mval]
  | f :: fs, k :: ks, h => by
    simp only [mval]
    exact mul_ne_zero (pow_ne_zero _ (h f (by simp)))
      (mval_ne_zero kv fs ks (fun g hg => h g (by simp [hg])))

end MVal

/-! ## Polynomial expressions over atoms -/

/-- A polynomial expression: a list of terms `(integer coefficient, atoms)`. -/
abbrev PE (A : Type) := List (ℤ × List A)

namespace PE
variable {A : Type}

def atom (a : A) : PE A := [(1, [a])]
def const (c : ℤ) : PE A := [(c, [])]
def smul (c : ℤ) (p : PE A) : PE A := p.map fun t => (c * t.1, t.2)
def sub (p q : PE A) : PE A := p ++ smul (-1) q
def mul (p q : PE A) : PE A := p.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)
def sum (l : List (PE A)) : PE A := l.flatten

end PE

section Ev
variable {A : Type} {K : Type*} [CommRing K]

def tev (e : A → K) (t : ℤ × List A) : K := (t.1 : K) * (t.2.map e).prod

def ev (e : A → K) (p : PE A) : K := (p.map (tev e)).sum

@[simp] lemma ev_nil (e : A → K) : ev e ([] : PE A) = 0 := rfl

lemma ev_cons (e : A → K) (t : ℤ × List A) (p : PE A) : ev e (t :: p) = tev e t + ev e p := by
  simp [ev]

@[simp] lemma ev_append (e : A → K) (p q : PE A) : ev e (p ++ q) = ev e p + ev e q := by
  simp [ev]

@[simp] lemma ev_atom (e : A → K) (a : A) : ev e (PE.atom a) = e a := by
  simp [ev, tev, PE.atom]

@[simp] lemma ev_const (e : A → K) (c : ℤ) : ev e (PE.const c : PE A) = (c : K) := by
  simp [ev, tev, PE.const]

@[simp] lemma ev_smul (e : A → K) (c : ℤ) (p : PE A) : ev e (PE.smul c p) = (c : K) * ev e p := by
  induction p with
  | nil => simp [PE.smul]
  | cons t ts ih =>
    simp only [PE.smul, List.map_cons] at ih ⊢
    rw [ev_cons, ev_cons, ih]
    simp only [tev, Int.cast_mul]
    ring

@[simp] lemma ev_sub (e : A → K) (p q : PE A) : ev e (PE.sub p q) = ev e p - ev e q := by
  simp [PE.sub]; ring

@[simp] lemma ev_mul (e : A → K) (p q : PE A) : ev e (PE.mul p q) = ev e p * ev e q := by
  induction p with
  | nil => simp [PE.mul]
  | cons s ss ih =>
    simp only [PE.mul, List.flatMap_cons] at ih ⊢
    rw [ev_append, ih, ev_cons]
    have h1 : ev e (q.map fun t => (s.1 * t.1, s.2 ++ t.2)) = tev e s * ev e q := by
      clear ih
      induction q with
      | nil => simp
      | cons t ts ih2 =>
        rw [List.map_cons, ev_cons, ev_cons, ih2]
        simp only [tev, Int.cast_mul, List.map_append, List.prod_append]
        ring
    rw [h1]; ring

@[simp] lemma ev_sum (e : A → K) (l : List (PE A)) : ev e (PE.sum l) = (l.map (ev e)).sum := by
  induction l with
  | nil => simp [PE.sum]
  | cons p ps ih =>
    simp only [PE.sum, List.flatten_cons] at ih ⊢
    rw [ev_append, ih]; simp

lemma sum_map_range (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end Ev

/-! ## Zero tests of cleared relations -/

/-- Record of a tested relation: the `zero` instruction, the tested register, the coefficient
registers, the cofactor exponent vectors of the terms and the common denominator exponents. -/
structure TRec where
  zi : ℕ
  Z : ℕ
  cs : List ℕ
  vs : List (List ℕ)
  E : List ℕ

section Test
variable {A : Type}

def dsum (dexp : A → List ℕ) : List A → List ℕ
  | [] => []
  | b :: bs => vadd (dexp b) (dsum dexp bs)

def termsOK (look : ℕ → Option Ins) (dexp : A → List ℕ) (E : List ℕ) :
    PE A → List ℕ → List (List ℕ) → Bool
  | [], [], [] => true
  | (c, atoms) :: ts, cr :: cs, v :: vs =>
    isIntLit c (look cr) && decide (vadd v (dsum dexp atoms) = E) && termsOK look dexp E ts cs vs
  | _, _, _ => false

def expSOP (fac : List ℕ) (num : A → ℕ) : PE A → List ℕ → List (List ℕ) → List (List ℕ)
  | (_, atoms) :: ts, cr :: cs, v :: vs =>
    (cr :: (monReg fac v ++ atoms.map num)) :: expSOP fac num ts cs vs
  | _, _, _ => []

def isZeroOf (Z zi : ℕ) : Option Ins → Bool
  | some (.zero i) => decide (i = Z) && decide (Z < zi)
  | _ => false

def testOK (look : ℕ → Option Ins) (one fuel : ℕ) (fac : List ℕ) (num : A → ℕ) (dexp : A → List ℕ)
    (rel : PE A) (R : TRec) : Bool :=
  isZeroOf R.Z R.zi (look R.zi) && termsOK look dexp R.E rel R.cs R.vs &&
    decide (rb look one fuel R.Z = expSOP fac num rel R.cs R.vs)

variable {K : Type*} [Field K]

/-- The fraction environment of a numerator table. -/
def fenv (kv : ℕ → K) (fac : List ℕ) (num : A → ℕ) (dexp : A → List ℕ) (b : A) : K :=
  kv (num b) / mval kv fac (dexp b)

lemma prod_fenv (kv : ℕ → K) (fac : List ℕ) (num : A → ℕ) (dexp : A → List ℕ)
    (hfac : ∀ f ∈ fac, kv f ≠ 0) : ∀ atoms : List A,
    (atoms.map (fenv kv fac num dexp)).prod * mval kv fac (dsum dexp atoms) =
      ((atoms.map num).map kv).prod
  | [] => by simp [dsum, mval]
  | b :: bs => by
    have ih := prod_fenv kv fac num dexp hfac bs
    have hb : mval kv fac (dexp b) ≠ 0 := mval_ne_zero kv fac _ hfac
    simp only [List.map_cons, List.prod_cons, dsum, mval_vadd]
    rw [← ih, fenv]
    field_simp

lemma sopVal_expSOP {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv)
    {look : ℕ → Option Ins} (hlook : ∀ r ins, look r = some ins → prog[r]? = some ins)
    (fac : List ℕ) (num : A → ℕ) (dexp : A → List ℕ) (E : List ℕ)
    (hfac : ∀ f ∈ fac, kv f ≠ 0) :
    ∀ (rel : PE A) (cs : List ℕ) (vs : List (List ℕ)), termsOK look dexp E rel cs vs = true →
      sopVal kv (expSOP fac num rel cs vs) = mval kv fac E * ev (fenv kv fac num dexp) rel
  | [], [], [], _ => by simp [expSOP, sopVal]
  | [], [], _ :: _, h => by simp [termsOK] at h
  | [], _ :: _, _, h => by simp [termsOK] at h
  | _ :: _, [], _, h => by simp [termsOK] at h
  | _ :: _, _ :: _, [], h => by simp [termsOK] at h
  | (c, atoms) :: ts, cr :: cs, v :: vs, h => by
    simp only [termsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hv⟩, hrest⟩ := h
    have ih := sopVal_expSOP T hlook fac num dexp E hfac ts cs vs hrest
    have hcr : kv cr = (c : K) := kv_of_isIntLit T hlook hc
    have hp := prod_fenv kv fac num dexp hfac atoms
    simp only [expSOP, sopVal, List.map_cons, List.sum_cons, List.prod_cons, List.map_append,
      List.prod_append] at ih ⊢
    rw [ih, ev_cons, prod_monReg, hcr, ← hp, ← hv, mval_vadd, tev]
    ring

theorem test_sound {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv)
    {look : ℕ → Option Ins} (hlook : ∀ r ins, look r = some ins → prog[r]? = some ins)
    {one fuel : ℕ} {fac : List ℕ} {num : A → ℕ} {dexp : A → List ℕ} {rel : PE A} {R : TRec}
    (hfac : ∀ f ∈ fac, kv f ≠ 0) (h : testOK look one fuel fac num dexp rel R = true) :
    ev (fenv kv fac num dexp) rel = 0 := by
  simp only [testOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz, ht⟩, hrb⟩ := h
  have hZ : kv R.Z = 0 := by
    cases hl : look R.zi with
    | none => rw [hl] at hz; simp [isZeroOf] at hz
    | some ins =>
      rw [hl] at hz
      cases ins with
      | zero i =>
        simp only [isZeroOf, Bool.and_eq_true, decide_eq_true_eq] at hz
        have := T.hzero R.zi i (hlook _ _ hl) (by omega)
        rw [hz.1] at this
        exact this
      | _ => simp [isZeroOf] at hz
  have h1 := rb_sound T hlook one fuel R.Z
  rw [hrb, sopVal_expSOP T hlook fac num dexp R.E hfac rel R.cs R.vs ht, hZ] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mval_ne_zero kv fac _ hfac)

end Test

/-! ## Triangular uniqueness -/

/-- A uniqueness step: `simple c0 a rest` is the relation `c0 * a + rest = 0` with `a` not in
`rest`; `gen rel piv` is a general relation, linear in `piv`. -/
inductive UStep (A : Type) where
  | simple (c0 : ℤ) (a : A) (rest : PE A)
  | gen (rel : PE A) (piv : A)

namespace UStep
variable {A : Type}

def rel : UStep A → PE A
  | simple c0 a rest => (c0, [a]) :: rest
  | gen rel _ => rel

def piv : UStep A → A
  | simple _ a _ => a
  | gen _ piv => piv

end UStep

section Unique
variable {A : Type} [DecidableEq A] {K : Type*} [Field K]

/-- The coefficient of the pivot in a relation linear in it. -/
def pivCoef (e : A → K) (rel : PE A) (piv : A) : K :=
  (rel.map fun t => if piv ∈ t.2 then (t.1 : K) * ((t.2.erase piv).map e).prod else 0).sum

def UStep.ok (known : List A) : UStep A → Bool
  | .simple c0 a rest => decide (c0 ≠ 0) && !known.contains a &&
      rest.all (fun t => t.2.all (fun b => known.contains b))
  | .gen rel piv => rel.all fun t => decide (t.2.count piv ≤ 1) &&
      t.2.all (fun b => decide (b = piv) || known.contains b)

def scopeOK : List A → List (UStep A) → Bool
  | _, [] => true
  | known, u :: us => u.ok known && scopeOK (u.piv :: known) us

lemma tev_diff (e e' : A → K) (piv : A) (t : ℤ × List A) (hlin : t.2.count piv ≤ 1)
    (hag : ∀ b ∈ t.2, b ≠ piv → e b = e' b) :
    tev e t - tev e' t =
      (if piv ∈ t.2 then (t.1 : K) * ((t.2.erase piv).map e).prod else 0) * (e piv - e' piv) := by
  split_ifs with hm
  · have h1 := List.prod_map_erase e hm
    have h2 := List.prod_map_erase e' hm
    have hnot : piv ∉ t.2.erase piv := by
      intro hin
      have := List.count_pos_iff.mpr hin
      rw [List.count_erase_self] at this
      omega
    have h3 : (t.2.erase piv).map e = (t.2.erase piv).map e' := by
      refine List.map_congr_left fun b hb => ?_
      exact hag b (List.mem_of_mem_erase hb) (fun hbp => hnot (hbp ▸ hb))
    simp only [tev]
    rw [← h1, ← h2, h3]
    ring
  · have h3 : t.2.map e = t.2.map e' := by
      refine List.map_congr_left fun b hb => ?_
      exact hag b hb (fun hbp => hm (hbp ▸ hb))
    simp only [tev, h3]
    ring

lemma ev_diff (e e' : A → K) (piv : A) : ∀ (rel : PE A),
    (∀ t ∈ rel, t.2.count piv ≤ 1) → (∀ t ∈ rel, ∀ b ∈ t.2, b ≠ piv → e b = e' b) →
    ev e rel - ev e' rel = pivCoef e rel piv * (e piv - e' piv)
  | [], _, _ => by simp [pivCoef]
  | t :: ts, hlin, hag => by
    have ih := ev_diff e e' piv ts (fun s hs => hlin s (by simp [hs]))
      (fun s hs => hag s (by simp [hs]))
    have h1 := tev_diff e e' piv t (hlin t (by simp)) (hag t (by simp))
    rw [ev_cons, ev_cons]
    simp only [pivCoef, List.map_cons, List.sum_cons] at ih ⊢
    linear_combination h1 + ih

lemma pivCoef_simple (e : A → K) (c0 : ℤ) (a : A) (rest : PE A)
    (h : ∀ t ∈ rest, a ∉ t.2) : pivCoef e ((c0, [a]) :: rest) a = (c0 : K) := by
  have h0 : (rest.map fun t : ℤ × List A =>
      if a ∈ t.2 then (t.1 : K) * ((t.2.erase a).map e).prod else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    simp only [h t ht, ↓reduceIte]
  simp only [pivCoef, List.map_cons, List.sum_cons, h0]
  simp

variable [CharZero K]

theorem agree_steps (e e' : A → K) : ∀ (us : List (UStep A)) (known : List A),
    (∀ b ∈ known, e b = e' b) → scopeOK known us = true →
    (∀ u ∈ us, ev e u.rel = 0 ∧ ev e' u.rel = 0) →
    (∀ rel piv, UStep.gen rel piv ∈ us → pivCoef e rel piv ≠ 0) →
    ∀ b, b ∈ us.map UStep.piv → e b = e' b
  | [], _, _, _, _, _ => by simp
  | u :: us, known, hk, hs, hev, hpc => by
    simp only [scopeOK, Bool.and_eq_true] at hs
    obtain ⟨hu, hs'⟩ := hs
    have hup : e u.piv = e' u.piv := by
      obtain ⟨h1, h2⟩ := hev u (by simp)
      cases u with
      | simple c0 a rest =>
        simp only [UStep.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hu
        obtain ⟨⟨hc0, hna⟩, hrest⟩ := hu
        have hnotin : ∀ t ∈ rest, a ∉ t.2 := fun t ht hin => hna (by simpa using hrest t ht a hin)
        have hd := ev_diff e e' a ((c0, [a]) :: rest)
          (by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · simp
            · rw [List.count_eq_zero_of_not_mem (hnotin t ht)]; omega)
          (by
            intro t ht b hb hne
            rcases List.mem_cons.mp ht with rfl | ht
            · simp only [List.mem_singleton] at hb; exact absurd hb hne
            · exact hk b (by simpa using hrest t ht b hb))
        rw [pivCoef_simple e c0 a rest hnotin] at hd
        simp only [UStep.rel] at h1 h2
        rw [h1, h2, sub_zero] at hd
        have hc : (c0 : K) ≠ 0 := Int.cast_ne_zero.mpr hc0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hc)
      | gen rel piv =>
        simp only [UStep.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, List.contains_eq_mem] at hu
        have hd := ev_diff e e' piv rel (fun t ht => (hu t ht).1)
          (by
            intro t ht b hb hne
            rcases (hu t ht).2 b hb with h | h
            · exact absurd h hne
            · exact hk b (by simpa using h))
        simp only [UStep.rel] at h1 h2
        rw [h1, h2, sub_zero] at hd
        exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (hpc rel piv (by simp)))
    intro b hb
    simp only [List.map_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hup
    · refine agree_steps e e' us (u.piv :: known) ?_ hs' (fun v hv => hev v (by simp [hv]))
        (fun rel piv hin => hpc rel piv (by simp [hin])) b hb
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hup
      · exact hk c hc

end Unique

end RP
end Saari.EqualMass
