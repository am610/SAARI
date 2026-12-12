import Saari.EqualMassDimOne.TriangleRPAlg

/-!
# Equal-Mass: straight-line program checker over `R_P[q,h,w]` (`0 sorry`)

A program is a list of instructions; instruction `r` defines register `r` (an element of
`R_P[q,h,w]`, i.e. a list of `≤ d = P.length` `α`-components), operands refer to earlier
registers (a later or missing register reads as `0`).

* `lit a`   : small explicit value, `a : List (List (List (List ℤ)))`, one `listToPoly3` row list
              per `α`-component (outer `w`, then `h`, then ascending `q`-coefficients);
* `atom k`  : packed data `atoms[k]` (one Kronecker-packed integer per `α`-component, decoded by
              `dec` and range-checked by `chk` against the hint `(dq, dh, dt, M)`);
* `add/sub/mul i j` : ring operations (`mul` reduces modulo `P`);
* `div i j dq dh dt M` : hidden numerator `N` with `reg j * N = reg i`; `reg j` must have at most
              one component (an element of `ℤ[q,h,w]`); the kernel computes `N` componentwise by
              integer division of packed values, range-checks it against the hint and verifies the
              identity by the Kronecker test;
* `zero i`  : assertion `reg i = 0` (Kronecker test).

The kernel (`decide +kernel` on `check … = true`) evaluates the whole program on packed integers
at `(q, h, w) = (B, B^D, B^(D*H))`, `B = 2^L`; registers are never stored.
`check_sound`: for every commutative ring `K` and `x` with `P(x) = 0`, the values
`val r = Σ_k x^k · eval3 q h w (reg r)_k` satisfy `RelAt` for every instruction.
-/

open scoped Polynomial

namespace Saari.EqualMass
namespace RP

/-- Instructions of a straight-line program over `R_P[q,h,w]`. -/
inductive Ins where
  | lit (a : Lit)
  | atom (k : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ) (dq dh dt : ℕ) (M : ℤ)
  | zero (i : ℕ)

/-- Packed atom: hint `(dq, dh, dt, M)` and one packed integer per `α`-component. -/
structure AtomD where
  dq : ℕ
  dh : ℕ
  dt : ℕ
  M : ℤ
  comps : List ℤ

instance : Inhabited AtomD := ⟨⟨0, 0, 0, 0, []⟩⟩

def Bq (L : ℕ) : ℤ := ((2 ^ L : ℕ) : ℤ)

/-! ## Generic evaluation -/

section Run
variable {R S : Type*} [CommRing R] [CommRing S]

def getR (acc : List (List R)) (i : ℕ) : List R := acc.getD i []

def stepR (Pc : List R) (litF : Lit → List R) (atomF : ℕ → List R) (divF : R → R → R)
    (acc : List (List R)) : Ins → List R
  | .lit a => litF a
  | .atom k => atomF k
  | .add i j => ladd (getR acc i) (getR acc j)
  | .sub i j => lsub (getR acc i) (getR acc j)
  | .mul i j => rmul Pc (getR acc i) (getR acc j)
  | .div i j _ _ _ _ => (getR acc i).map (fun z => divF z ((getR acc j).getD 0 0))
  | .zero _ => []

def runR (Pc : List R) (litF : Lit → List R) (atomF : ℕ → List R) (divF : R → R → R) :
    List Ins → List (List R) → List (List R)
  | [], acc => acc
  | ins :: rest, acc => runR Pc litF atomF divF rest (acc ++ [stepR Pc litF atomF divF acc ins])

lemma map_getR (φ : R →+* S) (acc : List (List R)) (i : ℕ) :
    (getR acc i).map φ = getR (acc.map (List.map φ)) i := by
  unfold getR
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases acc[i]? <;> simp

lemma map_stepR (φ : R →+* S) {Pc : List R} {litF : Lit → List R} {atomF : ℕ → List R}
    {divF : R → R → R} {Pc' : List S} {litF' : Lit → List S} {atomF' : ℕ → List S}
    {divF' : S → S → S} (hP : Pc.map φ = Pc') (hlit : ∀ a, (litF a).map φ = litF' a)
    (hatom : ∀ k, (atomF k).map φ = atomF' k) (hdiv : ∀ u v, φ (divF u v) = divF' (φ u) (φ v))
    (acc : List (List R)) (ins : Ins) :
    (stepR Pc litF atomF divF acc ins).map φ =
      stepR Pc' litF' atomF' divF' (acc.map (List.map φ)) ins := by
  cases ins with
  | lit a => exact hlit a
  | atom k => exact hatom k
  | add i j => simp only [stepR, map_ladd, map_getR]
  | sub i j => simp only [stepR, map_lsub, map_getR]
  | mul i j => simp only [stepR, map_rmul, map_getR, hP]
  | div i j _ _ _ _ =>
    simp only [stepR]
    rw [← map_getR φ acc i, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply, hdiv, map_getD, map_getR]
  | zero _ => rfl

lemma runR_prefix (Pc : List R) (litF : Lit → List R) (atomF : ℕ → List R) (divF : R → R → R) :
    ∀ (prog : List Ins) (acc : List (List R)), ∃ t, runR Pc litF atomF divF prog acc = acc ++ t
  | [], acc => ⟨[], by simp [runR]⟩
  | ins :: rest, acc => by
    obtain ⟨t, ht⟩ := runR_prefix Pc litF atomF divF rest (acc ++ [stepR Pc litF atomF divF acc ins])
    refine ⟨[stepR Pc litF atomF divF acc ins] ++ t, ?_⟩
    simp only [runR, ht, List.append_assoc]

omit [CommRing R] in
lemma getR_append_lt {acc : List (List R)} {i : ℕ} (t : List (List R)) (h : i < acc.length) :
    getR (acc ++ t) i = getR acc i := by
  simp [getR, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [CommRing R] in
lemma getR_snoc (acc : List (List R)) (v : List R) : getR (acc ++ [v]) acc.length = v := by
  simp [getR, List.getD_eq_getElem?_getD]

omit [CommRing R] in
lemma getR_of_ge {acc : List (List R)} {i : ℕ} (h : acc.length ≤ i) : getR acc i = [] := by
  simp [getR, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

end Run

/-! ## Relations satisfied by the register values -/

section Rel
variable {K : Type*} [CommRing K]

/-- Value of register `i` at `α = x`. -/
def val (x : K) (φ : Poly3Z →+* K) (regs : List (List Poly3Z)) (i : ℕ) : K :=
  lev x ((getR regs i).map φ)

/-- Operand value seen by register `r` (`0` unless `i < r`). -/
def valR (x : K) (φ : Poly3Z →+* K) (regs : List (List Poly3Z)) (r i : ℕ) : K :=
  if i < r then val x φ regs i else 0

/-- The relation proved for register `r` defined by an instruction. -/
def RelAt (x : K) (φ : Poly3Z →+* K) (atP : ℕ → List Poly3Z) (regs : List (List Poly3Z))
    (r : ℕ) : Ins → Prop
  | .lit a => val x φ regs r = lev x ((a.map listToPoly3).map φ)
  | .atom k => val x φ regs r = lev x ((atP k).map φ)
  | .add i j => val x φ regs r = valR x φ regs r i + valR x φ regs r j
  | .sub i j => val x φ regs r = valR x φ regs r i - valR x φ regs r j
  | .mul i j => val x φ regs r = valR x φ regs r i * valR x φ regs r j
  | .div i j _ _ _ _ => valR x φ regs r j * val x φ regs r = valR x φ regs r i
  | .zero i => valR x φ regs r i = 0

lemma val_append {x : K} {φ : Poly3Z →+* K} {regs : List (List Poly3Z)} (t : List (List Poly3Z))
    {i : ℕ} (h : i < regs.length) : val x φ (regs ++ t) i = val x φ regs i := by
  simp only [val, getR_append_lt t h]

lemma valR_append {x : K} {φ : Poly3Z →+* K} {regs : List (List Poly3Z)} (t : List (List Poly3Z))
    {r i : ℕ} (h : r < regs.length) : valR x φ (regs ++ t) r i = valR x φ regs r i := by
  unfold valR
  split_ifs with hi
  · exact val_append t (by omega)
  · rfl

lemma RelAt_append {x : K} {φ : Poly3Z →+* K} {atP : ℕ → List Poly3Z}
    {regs : List (List Poly3Z)} (t : List (List Poly3Z)) {r : ℕ} (h : r < regs.length)
    (ins : Ins) (hr : RelAt x φ atP regs r ins) : RelAt x φ atP (regs ++ t) r ins := by
  cases ins <;> simpa only [RelAt, val_append t h, valR_append t h] using hr

lemma valR_snoc (x : K) (φ : Poly3Z →+* K) (acc : List (List Poly3Z)) (v : List Poly3Z)
    (i : ℕ) : valR x φ (acc ++ [v]) acc.length i = val x φ acc i := by
  unfold valR
  split_ifs with hi
  · exact val_append _ hi
  · simp [val, getR_of_ge (show acc.length ≤ i by omega), lev]

lemma val_snoc (x : K) (φ : Poly3Z →+* K) (acc : List (List Poly3Z)) (v : List Poly3Z) :
    val x φ (acc ++ [v]) acc.length = lev x (v.map φ) := by
  simp only [val, getR_snoc]

end Rel

/-! ## The kernel check -/

def B0 : Bnd := ⟨0, 0, 0, 0⟩

def getB (accB : List Bnd) (i : ℕ) : Bnd := accB.getD i B0

def atomB (D : ℕ) (a : AtomD) : Bnd := ⟨a.dq, D * a.dh, a.dt, a.M⟩

def stepB (P : List ℤ) (D : ℕ) (atoms : List AtomD) (accB : List Bnd) : Ins → Bnd
  | .lit a => litBnd D a
  | .atom k => atomB D (atoms.getD k default)
  | .add i j => (getB accB i).join (getB accB j)
  | .sub i j => (getB accB i).join (getB accB j)
  | .mul i j => mulB (1 + pmax P) P.length ((getB accB i).prod (getB accB j))
  | .div _ _ dq dh dt M => ⟨dq, D * dh, dt, M⟩
  | .zero _ => B0

def kronOK (L D H : ℕ) (b : Bnd) : Bool :=
  decide (b.dq ≤ D) && decide (b.dv ≤ D * H) && decide (2 * b.M < Bq L)

def atomOK (d L D H J : ℕ) (a : AtomD) : Bool :=
  decide (a.comps.length ≤ d) && decide (0 ≤ a.M) && decide (a.dq ≤ D) &&
    a.comps.all (fun z => chk L D H a.dq a.dh a.dt a.M z 0 J)

def chkIns (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (accZ : List (List ℤ))
    (accB : List Bnd) : Ins → Bool
  | .lit a => decide (a.length ≤ P.length) && litOK D a
  | .atom k => atomOK P.length L D H J (atoms.getD k default)
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => true
  | .div i j dq dh dt M =>
    decide ((getR accZ j).length ≤ 1) && decide (0 ≤ M) && decide (dq ≤ D) &&
      kronOK L D H (((getB accB j).prod ⟨dq, D * dh, dt, M⟩).join (getB accB i)) &&
      (getR accZ i).all (fun z =>
        decide (z / (getR accZ j).getD 0 0 * (getR accZ j).getD 0 0 = z) &&
          chk L D H dq dh dt M (z / (getR accZ j).getD 0 0) 0 J)
  | .zero i => kronOK L D H (getB accB i) && (getR accZ i).all (fun z => decide (z = 0))

def litZ (L D H : ℕ) (a : Lit) : List ℤ :=
  a.map (evalList3 (Bq L) ((2 ^ (L * D) : ℕ) : ℤ) ((2 ^ (L * (D * H)) : ℕ) : ℤ))

def atomZ (atoms : List AtomD) (k : ℕ) : List ℤ := (atoms.getD k default).comps

def divZ (u v : ℤ) : ℤ := u / v

def checkW (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) :
    List Ins → List (List ℤ) → List Bnd → Bool
  | [], _, _ => true
  | ins :: rest, accZ, accB =>
    chkIns P L D H J atoms accZ accB ins &&
      checkW P L D H J atoms rest (accZ ++ [stepR P (litZ L D H) (atomZ atoms) divZ accZ ins])
        (accB ++ [stepB P D atoms accB ins])

/-- The kernel-checked certificate. -/
def check (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (prog : List Ins) : Bool :=
  decide (1 ≤ P.length) && decide (0 < D) && decide (0 < H) && checkW P L D H J atoms prog [] []

/-! ## Semantics and soundness -/

noncomputable def litP (a : Lit) : List Poly3Z := a.map listToPoly3

noncomputable def atomP (L D H J : ℕ) (atoms : List AtomD) (k : ℕ) : List Poly3Z :=
  (atoms.getD k default).comps.map (fun z => dec L D H z 0 J)

noncomputable def divP (L D H J : ℕ) (U V : Poly3Z) : Poly3Z :=
  dec L D H (evB L D H U / evB L D H V) 0 J

/-- The registers (semantic polynomials). -/
noncomputable def semRun (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (prog : List Ins) :
    List (List Poly3Z) :=
  runR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) prog []

section Sound
variable (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD)

lemma evB_C3 (p : ℤ) : evB L D H (C3 p) = p := by simp [evB, C3]

lemma Bh_eq : ((2 ^ (L * D) : ℕ) : ℤ) = Bq L ^ D := by simp [Bq, pow_mul]

lemma Bw_eq : ((2 ^ (L * (D * H)) : ℕ) : ℤ) = Bq L ^ (D * H) := by simp [Bq, pow_mul]

lemma stepZ_eq (acc : List (List Poly3Z)) (ins : Ins) :
    (stepR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) acc ins).map (evB L D H) =
      stepR P (litZ L D H) (atomZ atoms) divZ (acc.map (List.map (evB L D H))) ins := by
  refine map_stepR (evB L D H) ?_ ?_ ?_ ?_ acc ins
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id P]
    exact List.map_congr_left fun p _ => evB_C3 L D H p
  · intro a
    simp only [litP, litZ, List.map_map, Bh_eq]
    refine List.map_congr_left fun rows _ => ?_
    simp only [Function.comp_apply, evB, Bq]
    exact eval_listToPoly3 _ _ _ rows
  · intro k
    simp only [atomP, atomZ, List.map_map]
    conv_rhs => rw [← List.map_id (atoms.getD k default).comps]
    refine List.map_congr_left fun z _ => ?_
    simp [evB_dec]
  · intro u v
    simp [divP, divZ, evB_dec]

/-- Invariant of the checker walk. -/
structure Inv (acc : List (List Poly3Z)) (accZ : List (List ℤ)) (accB : List Bnd) : Prop where
  hZ : accZ = acc.map (List.map (evB L D H))
  hlen : accB.length = acc.length
  hPB : ∀ i, ∀ F ∈ getR acc i, PB D (getB accB i) F
  hM : ∀ i, 0 ≤ (getB accB i).M
  hd : ∀ i, (getR acc i).length ≤ P.length

lemma Inv_nil : Inv P L D H [] [] [] where
  hZ := rfl
  hlen := rfl
  hPB := fun i F hF => by simp [getR] at hF
  hM := fun i => by simp [getB, B0]
  hd := fun i => by simp [getR]

lemma getB_append_lt {accB : List Bnd} {i : ℕ} (t : List Bnd) (h : i < accB.length) :
    getB (accB ++ t) i = getB accB i := by
  simp [getB, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getB_snoc (accB : List Bnd) (b : Bnd) : getB (accB ++ [b]) accB.length = b := by
  simp [getB, List.getD_eq_getElem?_getD]

lemma getB_of_ge {accB : List Bnd} {i : ℕ} (h : accB.length ≤ i) : getB accB i = B0 := by
  simp [getB, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma Inv_snoc {acc : List (List Poly3Z)} {accZ : List (List ℤ)} {accB : List Bnd}
    (hI : Inv P L D H acc accZ accB) {v : List Poly3Z} {b : Bnd}
    (hv : ∀ F ∈ v, PB D b F) (hb : 0 ≤ b.M) (hvd : v.length ≤ P.length) :
    Inv P L D H (acc ++ [v]) (accZ ++ [v.map (evB L D H)]) (accB ++ [b]) where
  hZ := by rw [hI.hZ, List.map_append, List.map_singleton]
  hlen := by simp [hI.hlen]
  hPB := fun i F hF => by
    rcases lt_trichotomy i acc.length with hi | rfl | hi
    · rw [getR_append_lt _ hi] at hF
      rw [getB_append_lt _ (by rw [hI.hlen]; exact hi)]
      exact hI.hPB i F hF
    · rw [getR_snoc] at hF
      rw [← hI.hlen, getB_snoc]
      exact hv F hF
    · rw [getR_of_ge (by simp; omega)] at hF
      simp at hF
  hM := fun i => by
    rcases lt_trichotomy i acc.length with hi | rfl | hi
    · rw [getB_append_lt _ (by rw [hI.hlen]; exact hi)]; exact hI.hM i
    · rw [← hI.hlen, getB_snoc]; exact hb
    · rw [getB_of_ge (by simp [hI.hlen]; omega)]; simp [B0]
  hd := fun i => by
    rcases lt_trichotomy i acc.length with hi | rfl | hi
    · rw [getR_append_lt _ hi]; exact hI.hd i
    · rw [getR_snoc]; exact hvd
    · rw [getR_of_ge (by simp; omega)]; simp

lemma kron_zero {F : Poly3Z} {b : Bnd} (hF : PB D b F) (hM : 0 ≤ b.M)
    (hk : kronOK L D H b = true) (hD : 0 < D) (hH : 0 < H) (hev : evB L D H F = 0) : F = 0 := by
  simp only [kronOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hq, hv⟩, hB⟩ := hk
  exact poly3_eq_zero_of_kronecker (D := D) (Dv := D * H) (Nat.mul_pos hD hH) hM hB
    (qDegLt3_of_le hF.1 hq) (poly2CoeffBound_of_le hF.2.2 hv le_rfl) hev

lemma lev_single {R : Type*} [CommRing R] (x : R) (φ : Poly3Z →+* R) (l : List Poly3Z)
    (h : l.length ≤ 1) : lev x (l.map φ) = φ (l.getD 0 0) := by
  match l, h with
  | [], _ => simp [lev]
  | [a], _ => simp [lev]
  | _ :: _ :: _, h => simp at h

variable {P L D H J atoms}

theorem step_ok (hd1 : 1 ≤ P.length) (hD : 0 < D) (hH : 0 < H)
    {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0)
    {acc : List (List Poly3Z)} {accZ : List (List ℤ)} {accB : List Bnd}
    (hI : Inv P L D H acc accZ accB) (ins : Ins)
    (hc : chkIns P L D H J atoms accZ accB ins = true) :
    Inv P L D H (acc ++ [stepR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) acc ins])
      (accZ ++ [stepR P (litZ L D H) (atomZ atoms) divZ accZ ins])
      (accB ++ [stepB P D atoms accB ins]) ∧
    RelAt x (eval3 q h w) (atomP L D H J atoms)
      (acc ++ [stepR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) acc ins])
      acc.length ins := by
  have hZstep : stepR P (litZ L D H) (atomZ atoms) divZ accZ ins =
      (stepR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) acc ins).map (evB L D H) := by
    rw [hI.hZ, stepZ_eq]
  rw [hZstep]
  have hPK : (P.map C3).map (eval3 q h w) = P.map (Int.cast : ℤ → K) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show eval3 q h w (C3 p) = (Int.cast : ℤ → K) p
    simp [C3, eval3]
  have hd1' : 1 ≤ (P.map (Int.cast : ℤ → K)).length := by simpa using hd1
  have hx' : x ^ (P.map (Int.cast : ℤ → K)).length + lev x (P.map (Int.cast : ℤ → K)) = 0 := by
    simpa using hx
  cases ins with
  | lit a =>
    simp only [chkIns, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨Inv_snoc P L D H hI (PB_lit hD hc.2) (zmax_nonneg _) (by simpa [stepR, litP] using hc.1), ?_⟩
    simp only [RelAt, stepR, val_snoc, litP]
  | atom k =>
    simp only [chkIns, atomOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hlen, hM⟩, hdq⟩, hall⟩ := hc
    refine ⟨Inv_snoc P L D H hI (b := atomB D (atoms.getD k default)) ?_ hM
      (by simpa [stepR, atomP] using hlen), ?_⟩
    · intro F hF
      simp only [stepR, atomP, List.mem_map] at hF
      obtain ⟨z, hz, rfl⟩ := hF
      exact PB_dec hM hdq hD (hall z hz)
    · simp only [RelAt, stepR, val_snoc]
  | add i j =>
    refine ⟨Inv_snoc P L D H hI (PB_ladd (hI.hM i) (hI.hM j) _ _ (hI.hPB i) (hI.hPB j))
      (add_nonneg (hI.hM i) (hI.hM j)) (length_ladd_le _ _ _ (hI.hd i) (hI.hd j)), ?_⟩
    simp only [RelAt, stepR, valR_snoc, val, getR_snoc, map_ladd (R := Poly3Z) (S := K) (eval3 q h w), lev_ladd]
  | sub i j =>
    refine ⟨Inv_snoc P L D H hI (PB_lsub (hI.hM i) (hI.hM j) _ _ (hI.hPB i) (hI.hPB j))
      (add_nonneg (hI.hM i) (hI.hM j)) (length_lsub_le _ _ _ (hI.hd i) (hI.hd j)), ?_⟩
    simp only [RelAt, stepR, valR_snoc, val, getR_snoc, map_lsub (R := Poly3Z) (S := K) (eval3 q h w), lev_lsub]
  | mul i j =>
    have hp := prod_M_nonneg (hI.hM i) (hI.hM j)
    have hc1 : 1 ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
    refine ⟨Inv_snoc P L D H hI (b := mulB (1 + pmax P) P.length ((getB accB i).prod (getB accB j)))
      ?_ (hornM_nonneg (by linarith) hp _) ?_, ?_⟩
    · intro F hF
      have := PB_rmul P (hI.hM i) (hI.hM j) _ (hI.hPB j) _ (hI.hPB i) F hF
      exact PB_mono this le_rfl le_rfl le_rfl (hornM_mono hc1 hp (hI.hd i))
    · simp only [stepR]
      have hlen := length_rmul_le (P.map C3) (by simpa using hd1) (getR acc i) (getR acc j) (by simpa using hI.hd j)
      simpa using hlen
    · simp only [RelAt, stepR, valR_snoc, val, getR_snoc, map_rmul (eval3 q h w) (P.map C3), hPK]
      exact lev_rmul x _ hd1' hx' _ _ (by simpa using hI.hd j)
  | div i j dq dh dt M =>
    simp only [chkIns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hj1, hM⟩, hdq⟩, hk⟩, hall⟩ := hc
    set S : Poly3Z := (getR acc j).getD 0 0 with hS
    have hSZ : (getR accZ j).getD 0 0 = evB L D H S := by
      rw [hI.hZ, ← map_getR (evB L D H) acc j, ← map_getD (evB L D H) (getR acc j) 0, ← hS]
    have hj1' : (getR acc j).length ≤ 1 := by
      rw [hI.hZ, ← map_getR (evB L D H) acc j, List.length_map] at hj1; exact hj1
    have hPS : PB D (getB accB j) S := by
      rcases getD_mem_or (getR acc j) 0 0 with h0 | h0
      · exact hI.hPB j _ h0
      · rw [hS, h0]; exact PB_zero (hI.hM j)
    -- each component: `S * N = U`
    have hcomp : ∀ U ∈ getR acc i, S * divP L D H J U S = U ∧
        PB D ⟨dq, D * dh, dt, M⟩ (divP L D H J U S) := by
      intro U hU
      have hz : evB L D H U ∈ getR accZ i := by
        rw [hI.hZ, ← map_getR (evB L D H) acc i]; exact List.mem_map_of_mem hU
      obtain ⟨hdivz, hchk⟩ := hall _ hz
      rw [hSZ] at hdivz hchk
      have hN : PB D ⟨dq, D * dh, dt, M⟩ (divP L D H J U S) := PB_dec hM hdq hD hchk
      refine ⟨?_, hN⟩
      have hF := PB_sub (PB_mul hPS hN (hI.hM j) hM) (hI.hPB i U hU)
      have hF0 := kron_zero L D H hF (add_nonneg (prod_M_nonneg (hI.hM j) hM) (hI.hM i)) hk hD hH
        (by
          rw [map_sub (evB L D H) (S * divP L D H J U S) U, map_mul (evB L D H)]
          simp only [divP, evB_dec, pow_zero, mul_one]
          rw [mul_comm]; exact sub_eq_zero.mpr hdivz)
      exact sub_eq_zero.mp hF0
    refine ⟨Inv_snoc P L D H hI (b := ⟨dq, D * dh, dt, M⟩) ?_ hM ?_, ?_⟩
    · intro F hF
      simp only [stepR, List.mem_map] at hF
      obtain ⟨U, hU, rfl⟩ := hF
      exact (hcomp U hU).2
    · simpa [stepR] using hI.hd i
    · simp only [RelAt, stepR, valR_snoc, val, getR_snoc]
      rw [← hS, lev_single x _ _ hj1']
      have hUi : getR acc i = lsmul S ((getR acc i).map (fun z => divP L D H J z S)) := by
        unfold lsmul
        rw [List.map_map]
        conv_lhs => rw [← List.map_id (getR acc i)]
        exact List.map_congr_left fun U hU => ((hcomp U hU).1).symm
      conv_rhs => rw [hUi]
      rw [map_lsmul (eval3 q h w) S _, lev_lsmul]
  | zero i =>
    simp only [chkIns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨hk, hall⟩ := hc
    refine ⟨Inv_snoc P L D H hI (b := B0) (by simp [stepR]) (by simp [B0]) (by simp [stepR]), ?_⟩
    simp only [RelAt, stepR, valR_snoc, val]
    refine lev_eq_zero x _ fun y hy => ?_
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hy
    have hz : evB L D H U ∈ getR accZ i := by
      rw [hI.hZ, ← map_getR (evB L D H) acc i]; exact List.mem_map_of_mem hU
    rw [kron_zero L D H (hI.hPB i U hU) (hI.hM i) hk hD hH (hall _ hz), map_zero]

theorem walk (hd1 : 1 ≤ P.length) (hD : 0 < D) (hH : 0 < H)
    {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    ∀ (prog : List Ins) (acc : List (List Poly3Z)) (accZ : List (List ℤ)) (accB : List Bnd),
      Inv P L D H acc accZ accB → checkW P L D H J atoms prog accZ accB = true →
      ∀ (k : ℕ) (hk : k < prog.length),
        RelAt x (eval3 q h w) (atomP L D H J atoms)
          (runR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) prog acc) (acc.length + k)
          prog[k]
  | [], _, _, _, _, _, k, hk => absurd hk (by simp)
  | ins :: rest, acc, accZ, accB, hI, hc, k, hk => by
    simp only [checkW, Bool.and_eq_true] at hc
    obtain ⟨hI', hrel⟩ := step_ok hd1 hD hH x q h w hx hI ins hc.1
    have hc2 := hc.2
    simp only [runR]
    cases k with
    | zero =>
      obtain ⟨t, ht⟩ := runR_prefix (P.map C3) litP (atomP L D H J atoms) (divP L D H J) rest
        (acc ++ [stepR (P.map C3) litP (atomP L D H J atoms) (divP L D H J) acc ins])
      rw [ht]
      simpa using RelAt_append t (by simp) ins hrel
    | succ k =>
      have := walk hd1 hD hH x q h w hx rest _ _ _ hI' hc2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- **Soundness of the straight-line program checker.** -/
theorem check_sound {prog : List Ins} (hc : check P L D H J atoms prog = true)
    {K : Type*} [CommRing K] (x q h w : K)
    (hx : x ^ P.length + lev x (P.map (Int.cast : ℤ → K)) = 0) :
    ∀ (r : ℕ) (hr : r < prog.length),
      RelAt x (eval3 q h w) (atomP L D H J atoms) (semRun P L D H J atoms prog) r prog[r] := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd1, hD⟩, hH⟩, hw⟩ := hc
  intro r hr
  simpa [semRun] using walk hd1 hD hH x q h w hx prog [] [] [] (Inv_nil P L D H) hw r hr

end Sound

end RP
end Saari.EqualMass
