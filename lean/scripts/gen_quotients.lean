import Saari.EqualMassDimOne.TriangleElimMemData

/-!
# The stored quotients `qA3`, `qA4`, `qA5`

`lake env lean --run scripts/gen_quotients.lean j > Aj.txt` (from `lean/`, after a build) recomputes
the data of `Saari/EqualMassDimOne/TriangleElimQuot<j>.lean`: one line for each `k`, the packed
components of the coefficient of `h^k` in `G_j` divided by its boundary powers (`2`-adic Newton
iteration).  The proof does not use this file: the kernel checks the stored numbers.
-/

namespace Saari.EqualMass.Elim.Wit
open Split RP

/-- Residue modulo `2^K` (`M = 2^K`, `m = M - 1`). -/
def md (M m : ℕ) : Sg → Sg
  | .p n => .p (n &&& m)
  | .m n => .p ((M - (n &&& m)) &&& m)

/-- Residues modulo `2^K`, evaluated. -/
def rd {β : Type} (K : ℕ) (a : List (List Sg)) (k : List (List Sg) → β) : β :=
  fsh (a.map fun l => l.map (md (2 ^ K) (2 ^ K - 1))) k

/-- Newton iteration on component lists: from the inverse `x` of `D` modulo `2^k` to the inverse
modulo `2^K`. -/
def nwtS (Pn : List Sg) (D : List (List Sg)) (K : ℕ) : ℕ → ℕ → List (List Sg) → List (List Sg)
  | 0, _, x => x
  | f + 1, k, x =>
    if K ≤ k then x else
      let k' := min (2 * k) K
      rd k' D fun d => rd k' (rmulH Pn d x) fun u =>
      rd k' (rmulH Pn x (lsubH [[.p 2]] u)) fun x' => nwtS Pn D K f k' x'

/-- The product of a list of elements. -/
def prS (Pn : List Sg) : List (List (List Sg)) → List (List Sg)
  | [] => [[.p 1]]
  | [a] => a
  | a :: b :: l => rmulH Pn a (prS Pn (b :: l))

/-- The stripped coefficient `cz / (2^sh · ∏ ds)` with `K` bits per component (signed), computed on
component lists. -/
def azS (P : List ℤ) (K sh : ℕ) (ds : List (List ℤ)) (cz : List ℤ) : List ℤ :=
  let Pn := ngP P
  rd K (prS Pn (ds.map sg1)) fun D =>
  rd 1 D fun u => rd 1 (rmulH Pn u u) fun u2 => rd 1 (rmulH Pn u2 u) fun u3 =>
  rd 1 (rmulH Pn u3 u3) fun u6 => rd 1 (rmulH Pn u6 u6) fun u12 => rd 1 (rmulH Pn u12 u) fun x1 =>
  fsh (nwtS Pn D K 64 1 x1) fun x =>
  rd K (sg1 (cz.map fun c => c / ((2 ^ sh : ℕ) : ℤ))) fun c =>
  rd K (rmulH Pn c x) fun r =>
    r.map fun l => match l with
      | .p a :: _ => bif Nat.ble (2 ^ (K - 1)) a then -((2 ^ K - a : ℕ) : ℤ) else (a : ℤ)
      | _ => 0

end Saari.EqualMass.Elim.Wit

open Saari.EqualMass.Elim Saari.EqualMass.Elim.IndepData Fast Mem Split Cert

def hexN (n : ℕ) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def pack (t : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: cs => (c + 2 ^ (t - 1)).toNat + (pack t cs) <<< t

def main (a : List String) : IO Unit := do
  let j := a.head!.toNat!
  let sl := slS prof (VS prof iyS j) j
  let T := TzAllS prof ix
  for k in List.range (prof.dh j + 1) do
    let cz := CzS sl k
    let ds := (List.range prof.N).map fun i => (T.getD i []).getD (prof.v j k i) []
    let az := Wit.azS prof.P (prof.L * prof.lenA j k) (prof.L * prof.v j k 0) ds.tail cz
    let t := ix.tX j k 0
    unless (xzS prof T j k prof.N 0 az).getD prof.N [] == cz && az.all (mk prof.L t (prof.lenA j k)) do
      throw (IO.userError s!"quotient {j} {k} is wrong")
    IO.println (",".intercalate (az.map fun z => hexN (pack t (dg prof.L t (prof.lenA j k) z))))
