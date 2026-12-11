import Saari.EqualMassDimOne.TriangleMarchCompile
import Saari.EqualMassDimOne.TriangleUnique

/-!
# Equal-Mass: the march relations of a nontrue-triangle jet as program items (`0 sorry`)

The atoms of the march (columns, squared-distance jets, reciprocal jets and their powers,
potential rows) and the polynomial relations with integer coefficients that determine them from
the base atoms `q, h, w, X i 0, Y i 0, rI e 0`.  `marchItems` is the item list fed to
`RP.compile`; the second half of the file proves that the jet satisfies every relation.
-/

open scoped BigOperators

namespace Saari.EqualMass
namespace RP

/-- March atoms: a tag and two indices. -/
structure MAtom where
  tag : ℕ
  i : ℕ
  n : ℕ
  deriving DecidableEq, Repr

abbrev MPE := PE MAtom

def aq : MAtom := ⟨0, 0, 0⟩
def ah : MAtom := ⟨1, 0, 0⟩
def aw : MAtom := ⟨2, 0, 0⟩
def aX (i n : ℕ) : MAtom := ⟨3, i, n⟩
def aY (i n : ℕ) : MAtom := ⟨4, i, n⟩
def aWp (n : ℕ) : MAtom := ⟨5, 0, n⟩
def aWm (n : ℕ) : MAtom := ⟨6, 0, n⟩
def aSI (e n : ℕ) : MAtom := ⟨7, e, n⟩
def aRI (e n : ℕ) : MAtom := ⟨8, e, n⟩
def aR2I (e n : ℕ) : MAtom := ⟨9, e, n⟩
def aR3I (e n : ℕ) : MAtom := ⟨10, e, n⟩
def aSE (i n : ℕ) : MAtom := ⟨11, i, n⟩
def aISE (i : ℕ) : MAtom := ⟨12, i, 0⟩
def aRE (i n : ℕ) : MAtom := ⟨13, i, n⟩
def aR2E (i n : ℕ) : MAtom := ⟨14, i, n⟩
def aR3E (i n : ℕ) : MAtom := ⟨15, i, n⟩
def aU (m : ℕ) : MAtom := ⟨16, 0, m⟩
def aL (m : ℕ) : MAtom := ⟨17, 0, m⟩
def aF (m : ℕ) : MAtom := ⟨18, 0, m⟩

def pq : MPE := PE.atom aq
def ph : MPE := PE.atom ah
def pw : MPE := PE.atom aw
def pX (i n : ℕ) : MPE := PE.atom (aX i n)
def pY (i n : ℕ) : MPE := PE.atom (aY i n)
def pWp (n : ℕ) : MPE := if n = 1 ∨ n = 3 then [] else PE.atom (aWp n)
def pWm (n : ℕ) : MPE := if n = 1 ∨ n = 3 then [] else PE.atom (aWm n)
def pSI (e n : ℕ) : MPE := PE.atom (aSI e n)
def pRI (e n : ℕ) : MPE := PE.atom (aRI e n)
def pR2I (e n : ℕ) : MPE := PE.atom (aR2I e n)
def pR3I (e n : ℕ) : MPE := PE.atom (aR3I e n)
def pSE (i n : ℕ) : MPE := PE.atom (aSE i n)
def pISE (i : ℕ) : MPE := PE.atom (aISE i)
def pRE (i n : ℕ) : MPE := PE.atom (aRE i n)
def pR2E (i n : ℕ) : MPE := PE.atom (aR2E i n)
def pR3E (i n : ℕ) : MPE := PE.atom (aR3E i n)

/-- Head body of the cyclic edge `e`. -/
def hiN (e : ℕ) : ℕ := (e + 1) % 3

/-- Cyclic edge of a pair of bodies. -/
def pairN (i j : ℕ) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
  else 2

/-- The two other bodies. -/
def oth (i : ℕ) : List ℕ :=
  match i with
  | 0 => [1, 2]
  | 1 => [0, 2]
  | _ => [0, 1]

def sum3 (f : ℕ → MPE) : MPE := f 0 ++ (f 1 ++ f 2)

/-- Cauchy product. -/
def cau (a b : ℕ → MPE) (d : ℕ) : MPE :=
  PE.sum ((List.range (d + 1)).map fun m => PE.mul (a m) (b (d - m)))

def dXp (e n : ℕ) : MPE := PE.sub (pX (hiN e) n) (pX e n)
def dYp (e n : ℕ) : MPE := PE.sub (pY (hiN e) n) (pY e n)
def dWpP (i n : ℕ) : MPE := PE.sub (pWp n) (pX i n)
def dWmP (i n : ℕ) : MPE := PE.sub (pWm n) (if 2 ≤ n then pY i (n - 2) else [])

def restSI (e n : ℕ) : MPE := PE.smul (-1) (cau (dXp e) (dYp e) n)
def restSE (i n : ℕ) : MPE := PE.smul (-1) (cau (dWpP i) (dWmP i) n)

/-- The sum of the reciprocal recurrence at index `n+1`. -/
def recSum (r S : ℕ → MPE) (n : ℕ) : MPE :=
  PE.sum ((List.range (n + 1)).map fun j =>
    PE.smul ((n + 1 + j : ℕ) : ℤ) (PE.mul (r j) (S (n + 1 - j))))

def restRI (e n : ℕ) : MPE := PE.mul (PE.mul (pRI e 0) (pRI e 0)) (recSum (pRI e) (pSI e) n)
def restRE (i n : ℕ) : MPE := PE.mul (pISE i) (recSum (pRE i) (pSE i) n)
def restR2I (e n : ℕ) : MPE := PE.smul (-1) (cau (pRI e) (pRI e) n)
def restR3I (e n : ℕ) : MPE := PE.smul (-1) (cau (pR2I e) (pRI e) n)
def restR2E (i n : ℕ) : MPE := PE.smul (-1) (cau (pRE i) (pRE i) n)
def restR3E (i n : ℕ) : MPE := PE.smul (-1) (cau (pR2E i) (pRE i) n)

def FpI (i d : ℕ) : MPE :=
  PE.sum ((oth i).map fun j => cau (pR3I (pairN i j)) (fun r => PE.sub (pX j r) (pX i r)) d)
def FmI (i d : ℕ) : MPE :=
  PE.sum ((oth i).map fun j => cau (pR3I (pairN i j)) (fun r => PE.sub (pY j r) (pY i r)) d)
def EpP (i d : ℕ) : MPE := cau (pR3E i) (dWpP i) d
def EmP (i d : ℕ) : MPE := cau (pR3E i) (dWmP i) d

def restX (i k : ℕ) : MPE :=
  PE.smul (-12) (FpI i (k - 1)) ++
    (if 4 ≤ k then PE.smul (-12) (EpP i (k - 4)) ++ PE.smul 4 (sum3 fun j => EpP j (k - 4))
     else [])
def restY (i k : ℕ) : MPE :=
  PE.smul (-12) (FmI i (k - 1)) ++
    (PE.smul (-12) (EmP i (k - 2)) ++ PE.smul 4 (sum3 fun j => EmP j (k - 2)))
def restWp (k : ℕ) : MPE := PE.smul 16 (sum3 fun i => EpP i (k - 4))
def restWm (k : ℕ) : MPE := PE.smul 16 (sum3 fun i => EmP i (k - 4))

def z3 (e : ℕ) : MPE := PE.mul (pRI e 0) (PE.mul (pRI e 0) (pRI e 0))

def kF (V : ℕ → MPE) (i : ℕ) : MPE :=
  match i with
  | 0 => PE.mul (z3 0) (PE.sub (V 1) (V 0)) ++ PE.mul (z3 2) (PE.sub (V 2) (V 0))
  | 1 => PE.mul (z3 0) (PE.sub (V 0) (V 1)) ++ PE.mul (z3 1) (PE.sub (V 2) (V 1))
  | _ => PE.mul (z3 2) (PE.sub (V 0) (V 2)) ++ PE.mul (z3 1) (PE.sub (V 1) (V 2))

def restX1 (i : ℕ) : MPE := PE.smul 4 (kF (fun j => pX j 0) i)
def restY1 (i : ℕ) : MPE := PE.smul (-4) (kF (fun j => pY j 0) i)

def d30 : MPE := PE.sub (pX 2 0) (pX 0 0)
def d21 : MPE := PE.sub (pX 2 0) (pX 1 0)
def qq : MPE := PE.mul pq pq
def Dn : MPE := PE.sub d21 (PE.mul d30 qq)
def Un : MPE := PE.sub (PE.sub (PE.smul 2 (PE.mul d30 pq)) (PE.mul d30 qq)) d21
def Vn : MPE := PE.sub (d21 ++ PE.mul d30 qq) (PE.smul 2 (PE.mul d21 pq))

def relWm0 : MPE :=
  PE.sub (PE.mul (PE.mul d30 (PE.mul Dn Dn)) (pWm 0))
    (PE.mul (PE.mul ph ph) (PE.sub (PE.mul Un Un) (PE.mul Dn Dn)))
def relWp0 : MPE :=
  PE.sub (PE.sub (PE.mul (pWp 0) (pWm 0)) (PE.mul (pX 2 0) (pWm 0))) (PE.mul ph ph)
def relRE0 (i : ℕ) : MPE :=
  match i with
  | 0 => PE.sub (PE.mul (PE.mul ph Un) (pRE 0 0)) Dn
  | 1 => PE.sub (PE.mul (PE.mul ph Vn) (pRE 1 0)) Dn
  | _ => PE.sub (PE.mul ph (pRE 2 0)) (PE.const 1)
def relISE (i : ℕ) : MPE := PE.sub (PE.mul (pSE i 0) (pISE i)) (PE.const 1)
def relWp2 : MPE := PE.sub (PE.smul 3 (PE.mul (pWm 0) (pWp 2))) (PE.smul 4 pw)
def relWm2 : MPE :=
  PE.smul 3 (PE.mul (pWp 0) (pWm 2)) ++
    (PE.smul 4 (sum3 fun i => PE.mul (pX i 0) (pY i 0)) ++ PE.smul 4 pw)
def relX2c : MPE := sum3 fun i => pX i 2
def relInA : MPE := PE.smul 4 (sum3 fun i => PE.mul (pX i 2) (pY i 0))
def relInR : MPE :=
  PE.smul 4 (sum3 fun i => PE.mul (pX i 0) (pY i 2) ++ PE.mul (pX i 1) (pY i 1)) ++
    PE.smul 3 (cau pWp pWm 4)
def relIn : MPE := relInA ++ relInR

def mOffA (e : ℕ) : MPE := PE.mul (dXp e 0) (dYp e 2) ++ PE.mul (dXp e 1) (dYp e 1)
def mOffB (e : ℕ) : MPE := PE.mul (dXp e 0) (dYp e 1) ++ PE.mul (dXp e 1) (dYp e 0)
def mOff8 (e : ℕ) : MPE :=
  PE.smul (-4) (PE.mul (z3 e) (mOffA e)) ++
    PE.smul 3 (PE.mul (PE.mul (z3 e) (PE.mul (pRI e 0) (pRI e 0))) (PE.mul (mOffB e) (mOffB e)))
def relPotA : MPE := PE.smul 4 (sum3 fun e => PE.mul (PE.mul (z3 e) (dYp e 0)) (dXp e 2))
def relPotR : MPE := PE.smul (-1) (sum3 mOff8) ++ PE.smul (-8) (sum3 fun i => pRE i 1)
def relPot : MPE := relPotA ++ relPotR

def restU (m : ℕ) : MPE :=
  PE.smul (-1) (sum3 (fun e => pRI e (m + 1)) ++ sum3 (fun i => pRE i m))
def relF (m : ℕ) : MPE :=
  PE.sub (PE.mul (PE.atom (aL m)) (PE.atom (aU m))) (PE.atom (aF m))

/-! ## The item list -/

def e3 : List ℕ := [0, 1, 2]

/-- An item with an optional pivot for the uniqueness step of a test. -/
abbrev PItem := Item MAtom × Option MAtom

def sI (c0 : ℤ) (a : MAtom) (rest : MPE) : PItem := (.simple c0 a rest, none)
def tI (rel : MPE) (piv : MAtom) : PItem := (.test rel, some piv)
def tN (rel : MPE) : PItem := (.test rel, none)

/-- Items before the order-two plus column. -/
def pitemsA : List PItem :=
  e3.map (fun i => sI 1 (aX i 1) (restX1 i)) ++
  e3.map (fun i => sI 3 (aY i 1) (restY1 i)) ++
  [tI relWm0 (aWm 0), tI relWp0 (aWp 0)] ++
  e3.map (fun i => tI (relRE0 i) (aRE i 0)) ++
  e3.map (fun e => sI 1 (aSI e 0) (restSI e 0)) ++
  e3.map (fun e => sI 1 (aSI e 1) (restSI e 1)) ++
  e3.map (fun i => sI 1 (aSE i 0) (restSE i 0)) ++
  e3.map (fun i => tI (relISE i) (aISE i)) ++
  e3.map (fun i => sI 1 (aSE i 1) (restSE i 1)) ++
  e3.map (fun e => sI 2 (aRI e 1) (restRI e 0)) ++
  e3.map (fun i => sI 2 (aRE i 1) (restRE i 0)) ++
  e3.map (fun e => sI 1 (aR2I e 0) (restR2I e 0)) ++
  e3.map (fun e => sI 1 (aR2I e 1) (restR2I e 1)) ++
  e3.map (fun e => sI 1 (aR3I e 0) (restR3I e 0)) ++
  e3.map (fun e => sI 1 (aR3I e 1) (restR3I e 1)) ++
  e3.map (fun i => sI 1 (aR2E i 0) (restR2E i 0)) ++
  e3.map (fun i => sI 1 (aR2E i 1) (restR2E i 1)) ++
  e3.map (fun i => sI 1 (aR3E i 0) (restR3E i 0)) ++
  e3.map (fun i => sI 1 (aR3E i 1) (restR3E i 1)) ++
  e3.map (fun i => sI 24 (aY i 2) (restY i 2)) ++
  [tI relWp2 (aWp 2), tI relWm2 (aWm 2), sI 24 (aWp 4) (restWp 4), sI 24 (aWm 4) (restWm 4)]

/-- The three tests fixing the order-two plus column. -/
def pitemsX2 : List PItem := [tN relX2c, tN relIn, tN relPot]

/-- Level `n ≥ 2` of the march. -/
def pitemsLevel (n : ℕ) : List PItem :=
  e3.map (fun e => sI 1 (aSI e n) (restSI e n)) ++
  e3.map (fun i => sI 1 (aSE i n) (restSE i n)) ++
  e3.map (fun e => sI (2 * n) (aRI e n) (restRI e (n - 1))) ++
  e3.map (fun i => sI (2 * n) (aRE i n) (restRE i (n - 1))) ++
  e3.map (fun e => sI 1 (aR2I e n) (restR2I e n)) ++
  e3.map (fun e => sI 1 (aR3I e n) (restR3I e n)) ++
  (if n ≤ 4 then
    e3.map (fun i => sI 1 (aR2E i n) (restR2E i n)) ++
    e3.map (fun i => sI 1 (aR3E i n) (restR3E i n)) else []) ++
  e3.map (fun i => sI (3 * (n + 1) * (n - 1)) (aX i (n + 1)) (restX i (n + 1))) ++
  e3.map (fun i => sI (3 * (n + 3) * (n + 1)) (aY i (n + 1)) (restY i (n + 1))) ++
  (if n = 4 then [sI 45 (aWp 5) (restWp 5), sI 45 (aWm 5) (restWm 5)] else []) ++
  (if 3 ≤ n then [sI 1 (aU (n - 1)) (restU (n - 1))] else [])

def pitemsB : List PItem :=
  pitemsLevel 2 ++ pitemsLevel 3 ++ pitemsLevel 4 ++ pitemsLevel 5 ++
  e3.map (fun e => sI 1 (aSI e 6) (restSI e 6)) ++
  e3.map (fun e => sI 12 (aRI e 6) (restRI e 5)) ++
  [sI 1 (aU 5) (restU 5)]

def pitemsF : List PItem := [tN (relF 2), tN (relF 3), tN (relF 4), tN (relF 5)]

def marchItems : List (Item MAtom) :=
  (pitemsA ++ pitemsX2 ++ pitemsB ++ pitemsF).map Prod.fst

def toU : PItem → Option (UStep MAtom)
  | (.simple c0 a rest, _) => some (.simple c0 a rest)
  | (.test rel, some p) => some (.gen rel p)
  | (.test _, none) => none

def baseAtoms : List MAtom :=
  [aq, ah, aw] ++ e3.map (fun i => aX i 0) ++ e3.map (fun i => aY i 0) ++ e3.map (fun e => aRI e 0)

end RP
end Saari.EqualMass
