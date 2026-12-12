import Saari.EqualMassDimOne.TriangleMarchCore
import Saari.EqualMassDimOne.TriangleRPFast

/-!
# Equal-Mass: march program generator and combined check (`0 sorry`)

`compile` turns a list of relation items into a straight-line program for `RP.check`
(untrusted: its output is validated by `RP.testOK`).  `marchOK` is the single Bool evaluated by
the kernel; `march_sound` extracts the register trace and the relations for the fraction
environment of the numerator table.
-/

namespace Saari.EqualMass
namespace RP

/-- A relation item: `simple c0 a rest` defines the numerator of `a` from `c0 * a + rest = 0`
by hidden division and tests the relation; `test rel` only tests. -/
inductive Item (A : Type) where
  | simple (c0 : ℤ) (a : A) (rest : PE A)
  | test (rel : PE A)

def Item.rel {A : Type} : Item A → PE A
  | .simple c0 a rest => (c0, [a]) :: rest
  | .test rel => rel

/-- Program configuration (data). Registers `0 … nf-1` are the factor literals. -/
structure Cfg (A : Type) where
  P : List ℤ
  L : ℕ
  D : ℕ
  H : ℕ
  J : ℕ
  fuel : ℕ
  lits : List Lit
  nf : ℕ
  adj : List (Option ℕ)
  nm : List ℕ
  one : ℕ
  num0 : List (A × ℕ)
  dexp : List (A × List ℕ)
  hints : List (ℕ × ℕ × ℕ × ℕ)

/-- Generator state. -/
structure CSt (A : Type) where
  n : ℕ
  code : List Ins
  num : List (A × ℕ)
  recs : List TRec
  hints : List (ℕ × ℕ × ℕ × ℕ)
  ints : List (ℤ × ℕ)
  pw : List (List ℕ)
  cof : List (List ℕ × ℕ)

/-! ## Packed data -/

/-- A row of `p.1` integer coefficients packed in offset binary with `wd` bits each. -/
def unpackRow (wd : ℕ) (p : ℕ × ℕ) : List ℤ :=
  (List.range p.1).map fun k =>
    Int.ofNat ((p.2 >>> (wd * k)) % 2 ^ wd) - Int.ofNat (2 ^ (wd - 1))

/-- A packed literal: the coefficient width and the rows per `α`-component, `w`, `h`. -/
abbrev PLit := ℕ × List (List (List (ℕ × ℕ)))

def unpackLit (p : PLit) : Lit := p.2.map fun rows => rows.map fun hs => hs.map (unpackRow p.1)

/-- Exponent vectors packed with eight bits per entry. -/
def unpackExps (nf : ℕ) (x : ℕ) : List ℕ := (List.range nf).map fun k => (x >>> (8 * k)) % 256

/-- Division hints `(dq, dh, dt, bits)` packed as `dq + dh * 2^16 + dt * 2^24 + bits * 2^32`. -/
def unpackHint (x : ℕ) : ℕ × ℕ × ℕ × ℕ := (x % 2 ^ 16, (x >>> 16) % 2 ^ 8, (x >>> 24) % 2 ^ 8, x >>> 32)

/-- Packed instructions: the low three bits are the kind (`0` integer literal with sign bit and
magnitude, `1` add, `2` sub, `3` mul, `4` div with its hints, `5` zero, otherwise the empty
literal), followed by two sixteen-bit operands. -/
def unpackIns (x : ℕ) : Ins :=
  match x % 8 with
  | 0 => .lit [[[[if (x >>> 3) % 2 = 1 then -Int.ofNat (x >>> 4) else Int.ofNat (x >>> 4)]]]]
  | 1 => .add ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16)
  | 2 => .sub ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16)
  | 3 => .mul ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16)
  | 4 => .div ((x >>> 3) % 2 ^ 16) ((x >>> 19) % 2 ^ 16) ((x >>> 35) % 2 ^ 16)
      ((x >>> 51) % 2 ^ 8) ((x >>> 59) % 2 ^ 8) (Int.ofNat (2 ^ (x >>> 67)))
  | 5 => .zero ((x >>> 3) % 2 ^ 16)
  | _ => .lit []

/-- The program of packed literals and packed instructions. -/
def unpackProg (plits : List PLit) (codes : List ℕ) : List Ins :=
  plits.map (fun p => Ins.lit (unpackLit p)) ++ codes.map unpackIns

section Scale
variable {K : Type*} [Field K]

/-- Coefficientwise substitution `q ↦ c q` in a list of `q`-coefficients (`p` is the running
power of `c`). -/
def scl1 (c : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | p, a :: as => p * a :: scl1 c (p * c) as

/-- The literal `a(α; w, h, c q)`. -/
def scaleQ (c : ℤ) (a : Lit) : Lit := a.map fun r => r.map fun s => s.map (scl1 c 1)

lemma evL1_scl1 (c : ℤ) (q : K) : ∀ (as : List ℤ) (p : ℤ),
    evL1 q (scl1 c p as) = p * evL1 (c * q) as
  | [], p => by simp [scl1, evL1]
  | a :: as, p => by
    simp only [scl1, evL1, evL1_scl1 c q as (p * c)]
    push_cast
    ring

lemma evL2_scale (c : ℤ) (q h : K) : ∀ r : List (List ℤ),
    evL2 q h (r.map (scl1 c 1)) = evL2 (c * q) h r
  | [] => by simp [evL2]
  | s :: r => by
    simp only [List.map_cons, evL2, evL2_scale c q h r, evL1_scl1]
    push_cast
    ring

lemma evL3_scale (c : ℤ) (q h w : K) : ∀ r : List (List (List ℤ)),
    evL3 q h w (r.map fun s => s.map (scl1 c 1)) = evL3 (c * q) h w r
  | [] => by simp [evL3]
  | s :: r => by simp only [List.map_cons, evL3, evL3_scale c q h w r, evL2_scale]

/-- `scaleQ c a` at `q` is `a` at `c q`. -/
theorem litVal_scaleQ (c : ℤ) (x q h w : K) (a : Lit) :
    litVal x q h w (scaleQ c a) = litVal x (c * q) h w a := by
  unfold litVal scaleQ
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => evL3_scale c q h w r

end Scale

section Compile
variable {A : Type} [DecidableEq A]

def numOf (tbl : List (A × ℕ)) (b : A) : ℕ := (tbl.lookup b).getD 0
def dexpOf (tbl : List (A × List ℕ)) (b : A) : List ℕ := (tbl.lookup b).getD []

def vsub : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a - b) :: vsub as bs
  | [], _ => []
  | a :: as, [] => a :: as

def vmax : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => max a b :: vmax as bs
  | [], bs => bs
  | a :: as, [] => a :: as

def CSt.emit (s : CSt A) (ins : Ins) : CSt A × ℕ :=
  ({ s with n := s.n + 1, code := ins :: s.code }, s.n)

def CSt.div1 (s : CSt A) (i j : ℕ) : CSt A × ℕ :=
  match s.hints with
  | (dq, dh, dt, b) :: hs =>
    ({ s with n := s.n + 1, code := .div i j dq dh dt (Int.ofNat (2 ^ b)) :: s.code, hints := hs },
      s.n)
  | [] => ({ s with n := s.n + 1, code := .div i j 0 0 0 0 :: s.code }, s.n)

def CSt.int (s : CSt A) (c : ℤ) : CSt A × ℕ :=
  match s.ints.lookup c with
  | some r => (s, r)
  | none => ({ s with n := s.n + 1, code := .lit [[[[c]]]] :: s.code, ints := (c, s.n) :: s.ints }, s.n)

def pwChain (one i : ℕ) : ℕ → CSt A → ℕ → List ℕ → CSt A × List ℕ
  | 0, s, _, acc => (s, acc.reverse)
  | k + 1, s, prev, acc =>
    let s1 := s.emit (.mul prev i)
    let s2 := s1.1.div1 s1.2 one
    pwChain one i k s2.1 s2.2 (s2.2 :: acc)

def initPw (one : ℕ) : List ℕ → ℕ → CSt A → CSt A
  | [], _, s => s
  | mx :: rest, i, s =>
    let s1 := pwChain one i (mx - 1) s i [i]
    initPw one rest (i + 1) { s1.1 with pw := s1.1.pw ++ [s1.2] }

def cofChain (one : ℕ) : List (List ℕ) → List ℕ → CSt A → Option ℕ → CSt A × Option ℕ
  | p :: ps, k :: ks, s, acc =>
    if k = 0 then cofChain one ps ks s acc
    else
      match acc with
      | none => cofChain one ps ks s (some (p.getD (k - 1) 0))
      | some a =>
        let s1 := s.emit (.mul a (p.getD (k - 1) 0))
        let s2 := s1.1.div1 s1.2 one
        cofChain one ps ks s2.1 (some s2.2)
  | _, _, s, acc => (s, acc)

def getCof (one : ℕ) (s : CSt A) (v : List ℕ) : CSt A × Option ℕ :=
  match s.cof.lookup v with
  | some r => (s, some r)
  | none =>
    let s1 := cofChain one s.pw v s none
    match s1.2 with
    | some r => ({ s1.1 with cof := (v, r) :: s1.1.cof }, some r)
    | none => (s1.1, none)

def mulAtoms : List A → CSt A → ℕ → CSt A × ℕ
  | [], s, r => (s, r)
  | b :: bs, s, r =>
    let s1 := s.emit (.mul r (numOf s.num b))
    mulAtoms bs s1.1 s1.2

/-- Emit one term; returns the state, the term register, the coefficient register and the
cofactor exponents. -/
def mkTerm (cfg : Cfg A) (E : List ℕ) (s : CSt A) (t : ℤ × List A) :
    CSt A × ℕ × ℕ × List ℕ :=
  let v := vsub E (dsum (dexpOf cfg.dexp) t.2)
  let s1 := s.int t.1
  let s2 := getCof cfg.one s1.1 v
  let s3 : CSt A × ℕ := match s2.2 with
    | some c => s2.1.emit (.mul s1.2 c)
    | none => (s2.1, s1.2)
  let s4 := mulAtoms t.2 s3.1 s3.2
  (s4.1, s4.2, s1.2, v)

/-- Emit the terms and their running sum. Returns the state, the sum register and the
(reversed) coefficient registers and cofactor exponents. -/
def mkTerms (cfg : Cfg A) (E : List ℕ) :
    PE A → CSt A → Option ℕ → List ℕ → List (List ℕ) → CSt A × Option ℕ × List ℕ × List (List ℕ)
  | [], s, acc, cs, vs => (s, acc, cs, vs)
  | t :: ts, s, acc, cs, vs =>
    let r := mkTerm cfg E s t
    match acc with
    | none => mkTerms cfg E ts r.1 (some r.2.1) (r.2.2.1 :: cs) (r.2.2.2 :: vs)
    | some a =>
      let s1 := r.1.emit (.add a r.2.1)
      mkTerms cfg E ts s1.1 (some s1.2) (r.2.2.1 :: cs) (r.2.2.2 :: vs)

def divUnit (adj : Option ℕ) (nm : ℕ) : ℕ → CSt A → ℕ → CSt A × ℕ
  | 0, s, x => (s, x)
  | k + 1, s, x =>
    let s1 : CSt A × ℕ := match adj with
      | some r => s.emit (.mul x r)
      | none => (s, x)
    let s2 := s1.1.div1 s1.2 nm
    divUnit adj nm k s2.1 s2.2

def divChain : List (Option ℕ) → List ℕ → List ℕ → CSt A → ℕ → CSt A × ℕ
  | ad :: ads, nm :: nms, k :: ks, s, x =>
    let s1 := divUnit ad nm k s x
    divChain ads nms ks s1.1 s1.2
  | _, _, _, s, x => (s, x)

def Eof (cfg : Cfg A) (rel : PE A) : List ℕ :=
  rel.foldl (fun acc t => vmax acc (dsum (dexpOf cfg.dexp) t.2)) (List.replicate cfg.nf 0)

def step (cfg : Cfg A) (s : CSt A) : Item A → CSt A
  | .test rel =>
    let E := Eof cfg rel
    let r := mkTerms cfg E rel s none [] []
    match r.2.1 with
    | none => r.1
    | some Z =>
      let s1 := r.1.emit (.zero Z)
      { s1.1 with recs := ⟨s1.2, Z, r.2.2.1.reverse, r.2.2.2.reverse, E⟩ :: s1.1.recs }
  | .simple c0 a rest =>
    let E := Eof cfg ((c0, [a]) :: rest)
    let r := mkTerms cfg E rest s none [] []
    match r.2.1 with
    | none =>
      let s1 := r.1.emit (.lit [])
      let s2 : CSt A := { s1.1 with num := (a, s1.2) :: s1.1.num }
      let t := mkTerm cfg E s2 (c0, [a])
      let s3 := t.1.emit (.zero t.2.1)
      { s3.1 with recs := ⟨s3.2, t.2.1, [t.2.2.1], [t.2.2.2], E⟩ :: s3.1.recs }
    | some R =>
      let v0 := vsub E (dexpOf cfg.dexp a)
      let s1 := divChain cfg.adj cfg.nm v0 r.1 R
      let s2 := s1.1.int (-c0)
      let s3 := s2.1.div1 s1.2 s2.2
      let s4 : CSt A := { s3.1 with num := (a, s3.2) :: s3.1.num }
      let t := mkTerm cfg E s4 (c0, [a])
      let s5 := t.1.emit (.add t.2.1 R)
      let s6 := s5.1.emit (.zero s5.2)
      { s6.1 with recs := ⟨s6.2, s5.2, t.2.2.1 :: r.2.2.1.reverse, t.2.2.2 :: r.2.2.2.reverse, E⟩
          :: s6.1.recs }

/-- The largest cofactor exponents needed by the items. -/
def pwNeed (cfg : Cfg A) (items : List (Item A)) : List ℕ :=
  items.foldl (fun acc it =>
    it.rel.foldl (fun acc2 t => vmax acc2 (vsub (Eof cfg it.rel) (dsum (dexpOf cfg.dexp) t.2))) acc)
    (List.replicate cfg.nf 0)

def compile (cfg : Cfg A) (items : List (Item A)) : CSt A :=
  items.foldl (step cfg)
    (initPw cfg.one (pwNeed cfg items) 0
      ⟨cfg.lits.length, [], cfg.num0, [], cfg.hints, [], [], []⟩)

/-- The compiled program: the literal prefix followed by the generated code. -/
def cprog (cfg : Cfg A) (items : List (Item A)) : List Ins :=
  cfg.lits.map Ins.lit ++ (compile cfg items).code.reverse

/-- The final numerator table. -/
def cnum (cfg : Cfg A) (items : List (Item A)) : A → ℕ := numOf (compile cfg items).num

def recsOK (look : ℕ → Option Ins) (one fuel : ℕ) (fac : List ℕ) (num : A → ℕ)
    (dexp : A → List ℕ) : List (Item A) → List TRec → Bool
  | [], [] => true
  | it :: its, R :: Rs =>
    testOK look one fuel fac num dexp it.rel R && recsOK look one fuel fac num dexp its Rs
  | _, _ => false

/-- The combined kernel check. -/
def marchOK (cfg : Cfg A) (items : List (Item A)) : Bool :=
  check cfg.P cfg.L cfg.D cfg.H cfg.J [] (cprog cfg items) &&
    recsOK (lookI (mkIdx (cprog cfg items))) cfg.one cfg.fuel (List.range cfg.nf)
      (cnum cfg items) (dexpOf cfg.dexp) items (compile cfg items).recs.reverse

lemma cprog_lit (cfg : Cfg A) (items : List (Item A)) (i : ℕ) (a : Lit)
    (h : cfg.lits[i]? = some a) : (cprog cfg items)[i]? = some (.lit a) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  unfold cprog
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, h]
  rfl

variable {K : Type*} [Field K]

/-- The register values of the compiled program at a point. -/
noncomputable def ckv (cfg : Cfg A) (items : List (Item A)) (x q h w : K) : ℕ → K :=
  val x (eval3 q h w) (semRun cfg.P cfg.L cfg.D cfg.H cfg.J [] (cprog cfg items))

omit [DecidableEq A] in
lemma recs_sound {x q h w : K} {prog : List Ins} {kv : ℕ → K} (T : Trace x q h w prog kv)
    {look : ℕ → Option Ins} (hlook : ∀ r ins, look r = some ins → prog[r]? = some ins)
    {one fuel : ℕ} {fac : List ℕ} {num : A → ℕ} {dexp : A → List ℕ}
    (hfac : ∀ f ∈ fac, kv f ≠ 0) :
    ∀ (items : List (Item A)) (Rs : List TRec),
      recsOK look one fuel fac num dexp items Rs = true →
      ∀ it ∈ items, ev (fenv kv fac num dexp) it.rel = 0
  | [], _, _, it, hit => by simp at hit
  | _ :: _, [], h, _, _ => by simp [recsOK] at h
  | i0 :: its, R :: Rs, h, it, hit => by
    simp only [recsOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hit with rfl | hit
    · exact test_sound T hlook hfac h.1
    · exact recs_sound T hlook hfac its Rs h.2 it hit

/-- **Soundness of the combined check.** -/
theorem march_sound {cfg : Cfg A} {items : List (Item A)} (hok : marchOK cfg items = true)
    (x q h w : K) (hx : x ^ cfg.P.length + lev x (cfg.P.map (Int.cast : ℤ → K)) = 0) :
    Trace x q h w (cprog cfg items) (ckv cfg items x q h w) ∧
    ((∀ f, f < cfg.nf → ckv cfg items x q h w f ≠ 0) →
      ∀ it ∈ items, ev (fenv (ckv cfg items x q h w) (List.range cfg.nf) (cnum cfg items)
        (dexpOf cfg.dexp)) it.rel = 0) := by
  simp only [marchOK, Bool.and_eq_true] at hok
  have T := trace_of_check hok.1 x q h w hx
  refine ⟨T, fun hfac it hit => ?_⟩
  exact recs_sound T (lookI_mkIdx _) (fun f hf => hfac f (List.mem_range.mp hf)) items _ hok.2 it hit

/-! ## The check on explicit data

The generator above is run outside the kernel; the kernel receives the program, the numerator
table, the denominator exponents, the integer-literal table and the two registers of each
test, and recomputes the test records. -/

def mkRec (dexp : A → List ℕ) (nf : ℕ) (intT : List (ℤ × ℕ)) (rel : PE A) (z : ℕ × ℕ) : TRec :=
  ⟨z.1, z.2, rel.map (fun t => (intT.lookup t.1).getD 0),
    rel.map (fun t => vsub (rel.foldl (fun acc t => vmax acc (dsum dexp t.2))
      (List.replicate nf 0)) (dsum dexp t.2)),
    rel.foldl (fun acc t => vmax acc (dsum dexp t.2)) (List.replicate nf 0)⟩

def mkRecs (dexp : A → List ℕ) (nf : ℕ) (intT : List (ℤ × ℕ)) :
    List (Item A) → List (ℕ × ℕ) → List TRec
  | it :: its, z :: zs => mkRec dexp nf intT it.rel z :: mkRecs dexp nf intT its zs
  | _, _ => []

/-- The combined kernel check on explicit data. -/
def marchOKd (P : List ℤ) (L D H J : ℕ) (prog : List Ins) (one fuel nf : ℕ) (num : A → ℕ)
    (dexp : A → List ℕ) (intT : List (ℤ × ℕ)) (items : List (Item A)) (zs : List (ℕ × ℕ)) :
    Bool :=
  checkF P L D H J [] prog &&
    recsOK (lookI (mkIdx prog)) one fuel (List.range nf) num dexp items
      (mkRecs dexp nf intT items zs)

/-- The register values of a program at a point. -/
noncomputable def pkv (P : List ℤ) (L D H J : ℕ) (prog : List Ins) (x q h w : K) : ℕ → K :=
  val x (eval3 q h w) (semRun P L D H J [] prog)

omit [DecidableEq A] in
/-- **Soundness of the combined check on explicit data.** -/
theorem march_sound_d {P : List ℤ} {L D H J : ℕ} {prog : List Ins} {one fuel nf : ℕ}
    {num : A → ℕ} {dexp : A → List ℕ} {intT : List (ℤ × ℕ)} {items : List (Item A)}
    {zs : List (ℕ × ℕ)}
    (hok : marchOKd P L D H J prog one fuel nf num dexp intT items zs = true)
    (x q h w : K) (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    Trace x q h w prog (pkv P L D H J prog x q h w) ∧
    ((∀ f, f < nf → pkv P L D H J prog x q h w f ≠ 0) →
      ∀ it ∈ items, ev (fenv (pkv P L D H J prog x q h w) (List.range nf) num dexp) it.rel = 0) := by
  simp only [marchOKd, Bool.and_eq_true] at hok
  have T := trace_of_check (check_of_checkF hok.1) x q h w hx
  refine ⟨T, fun hfac it hit => ?_⟩
  exact recs_sound T (lookI_mkIdx _) (fun f hf => hfac f (List.mem_range.mp hf)) items _ hok.2 it hit

lemma unpackProg_lit (plits : List PLit) (codes : List ℕ) (i : ℕ) (p : PLit)
    (h : plits[i]? = some p) : (unpackProg plits codes)[i]? = some (.lit (unpackLit p)) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  unfold unpackProg
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, h]
  rfl

end Compile

end RP
end Saari.EqualMass
