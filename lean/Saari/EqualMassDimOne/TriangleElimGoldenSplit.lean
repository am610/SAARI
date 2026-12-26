import Saari.EqualMassDimOne.TriangleElimProf
import Saari.EqualMassDimOne.TriangleElimSplit

/-!
# Equal-Mass, dimension one: `Prof.heavy` with products of short numbers

`heavyS f w j` is `Prof.heavy j` with every product of packed integers computed by `Split.mZ`;
`heavyS_eq` proves that the two checks are the same.
-/

namespace Saari.EqualMass
namespace Elim
open RP ElimDet Split

/-- `evZ` with the products `mZ f w`. -/
def evZS (f w : ℕ) (P : List ℤ) (L D H : ℕ) : ℕ → E → List ℤ
  | _, .lit a => litZ L D H a
  | _, .ql comps => comps.map (evalListInt (Bq L))
  | t, .add a b => ladd (evZS f w P L D H (2 * t) a) (evZS f w P L D H (2 * t + 1) b)
  | t, .sub a b => lsub (evZS f w P L D H (2 * t) a) (evZS f w P L D H (2 * t + 1) b)
  | t, .mul a b => rmulS P f w t (evZS f w P L D H (2 * t) a) (evZS f w P L D H (2 * t + 1) b)

lemma evZS_eq (f w : ℕ) (P : List ℤ) (L D H : ℕ) : ∀ t e, evZS f w P L D H t e = evZ P L D H e
  | _, .lit _ => rfl
  | _, .ql _ => rfl
  | t, .add a b => by rw [evZS, evZ, evZS_eq f w P L D H _ a, evZS_eq f w P L D H _ b]
  | t, .sub a b => by rw [evZS, evZ, evZS_eq f w P L D H _ a, evZS_eq f w P L D H _ b]
  | t, .mul a b => by rw [evZS, evZ, rmulS_eq, evZS_eq f w P L D H _ a, evZS_eq f w P L D H _ b]

def chkS' (f w : ℕ) (P : List ℤ) (L D H : ℕ) (e : E) : Bool :=
  decide (1 ≤ P.length) && decide (0 < D) && decide (0 < H) && ok P D e &&
    kronOK L D H (bnd P D e) && (evZS f w P L D H 1 e).all (fun z => decide (z = 0))

lemma chkS'_eq (f w : ℕ) (P : List ℤ) (L D H : ℕ) (e : E) : chkS' f w P L D H e = chk P L D H e := by
  rw [chkS', evZS_eq, chk]

namespace Prof
variable (Pr : Prof) (f w : ℕ)

def hslS (j : ℕ) : List (List ℤ) :=
  (evZS f w Pr.P Pr.L Pr.D Pr.H 1 (Pr.resE j)).map (bdZ (Pr.L * Pr.D) (Pr.dh j + 1))

def CcS (j k : ℕ) : List (List ℤ) :=
  (Pr.hslS f w j).map fun sl => bdZ Pr.L (Pr.lenC j k) (sl.getD k 0)

lemma CcS_eq (j k : ℕ) : Pr.CcS f w j k = Pr.Cc j k := by
  rw [CcS, hslS, evZS_eq]; rfl

def chkAS (j : ℕ) : Bool :=
  chkS' f w Pr.P Pr.L Pr.D Pr.H
    (Pr.resE j - E.sum ((List.range (Pr.dh j + 1)).map fun k =>
      E.ql (Pr.CcS f w j k) * E.lit (hPow k)))

def numZS (j k : ℕ) : List ℤ :=
  evZS f w Pr.P Pr.LB 1 1 1
    (monE (fun i => E.ql (Pr.adj i)) (Pr.v j k) Pr.N * E.ql (Pr.CcS f w j k))

def AcS (j k : ℕ) : List (List ℤ) :=
  (Pr.numZS f w j k).map fun z => bdZ Pr.LB (Pr.lenA j k) (z / Pr.denZ j k)

lemma AcS_eq (j k : ℕ) : Pr.AcS f w j k = Pr.Ac j k := by
  rw [AcS, numZS, evZS_eq, CcS_eq]; rfl

def chkBS (j k : ℕ) : Bool :=
  chkS' f w Pr.P Pr.LB Pr.DB Pr.HB
    (E.ql (Pr.CcS f w j k) -
      monE (fun i => E.ql (Pr.S i)) (Pr.v j k) Pr.N * E.ql (Pr.AcS f w j k))

def redOKS (j : ℕ) : Bool :=
  allC (fun t => allC (fun k =>
    decide (redP Pr.p (Pr.roots.getD t 0) (Pr.AcS f w j k) = Pr.abar j t k)) (Pr.dh j + 1))
    Pr.roots.length

/-- `Prof.heavy` with products of short numbers. -/
def heavyS (j : ℕ) : Bool :=
  Pr.chkAS f w j && allC (fun k => Pr.chkBS f w j k) (Pr.dh j + 1) && Pr.redOKS f w j

theorem heavyS_eq (j : ℕ) : Pr.heavyS f w j = Pr.heavy j := by
  simp only [heavyS, heavy, chkAS, chkA, chkBS, chkB, redOKS, redOK, chkS'_eq, CcS_eq, AcS_eq]

end Prof
end Elim
end Saari.EqualMass
