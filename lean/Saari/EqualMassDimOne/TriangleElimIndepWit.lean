import Mathlib.Data.Int.Basic

/-!
# Equal-Mass, dimension one: the `2`-adic quotient witness (plain computation)

`azW` divides a packed element of `ℤ[α]/(P)` by a product of packed elements, `2`-adically.  Nothing
is proved about it: its value is certified afterwards (`Prof.chkK`).  Products modulo `P` are single
multiplications of integers packed in `α` (`pmul`), reduced by one integer division by the packed
`P`; the inverse is a Newton iteration from the inverse modulo `2` (a `13`-th power).
-/

namespace Saari.EqualMass
namespace Elim
namespace Wit

/-- Pack natural digits at slot width `s`. -/
def pk (s : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: cs, sh, acc => pk s cs (sh + s) (acc + (c <<< sh))

/-- `n` digits of slot width `s`, each masked by `m`. -/
def dgt (s m : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x &&& m) :: dgt s m n (x >>> s)

def pkZ (s : ℕ) : List ℤ → ℕ → ℤ → ℤ
  | [], _, acc => acc
  | c :: cs, sh, acc => pkZ s cs (sh + s) (acc + c * ((2 ^ sh : ℕ) : ℤ))

/-- The packed monic polynomial `P`. -/
def Pm (P : List ℤ) (s : ℕ) : ℕ := (pkZ s P 0 0 + ((2 ^ (s * P.length) : ℕ) : ℤ)).toNat

/-- The packed offset `2^(s-1)` in every slot. -/
def Of (d s : ℕ) : ℕ := 2 ^ (s - 1) * ((2 ^ (s * d) - 1) / (2 ^ s - 1))

/-- Product modulo `P` and `2^K` of digit lists (slot width `s`, mask `m = 2^K - 1`). -/
def pmul (d s pm o m : ℕ) (a b : List ℕ) : List ℕ :=
  let r := (pk s a 0 0 * pk s b 0 0) % pm
  dgt s m d (if 2 * r < pm then r + o else r + o - pm)

def tm (M m : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => ((M + 2 - c) &&& m) :: cs.map fun c => (M - c) &&& m

/-- Newton iteration: from the inverse `x` of `D` modulo `2^k` to the inverse modulo `2^K`. -/
def nwt (P : List ℤ) (D : List ℕ) (K : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, x => x
  | f + 1, k, x =>
    if K ≤ k then x else
      let k' := min (2 * k) K
      let s := 2 * k' + 32
      let pm := Pm P s
      let o := Of P.length s
      let m := 2 ^ k' - 1
      let t := pmul P.length s pm o m (D.map (· &&& m)) x
      nwt P D K f k' (pmul P.length s pm o m x (tm (m + 1) m t))

def prodL (f : List ℕ → List ℕ → List ℕ) : List (List ℕ) → List ℕ
  | [] => [1]
  | [a] => a
  | a :: b :: l => f a (prodL f (b :: l))

/-- The stripped coefficient `cz / (2^sh · ∏ ds)` with `K` bits per component (signed). -/
def azW (P : List ℤ) (K sh : ℕ) (ds : List (List ℤ)) (cz : List ℤ) : List ℤ :=
  let d := P.length
  let s := 2 * K + 32
  let pm := Pm P s
  let o := Of d s
  let m := 2 ^ K - 1
  let D := prodL (pmul d s pm o m) (ds.map fun l => l.map fun c => (c % ((2 ^ K : ℕ) : ℤ)).toNat)
  let p1 := pmul d 34 (Pm P 34) (Of d 34) 1
  let u := D.map (· &&& 1)
  let u3 := p1 (p1 u u) u
  let u6 := p1 u3 u3
  let x := nwt P D K 64 1 (p1 (p1 u6 u6) u)
  let c := cz.map fun c => ((c / ((2 ^ sh : ℕ) : ℤ)) % ((2 ^ K : ℕ) : ℤ)).toNat
  (pmul d s pm o m c x).map fun (a : ℕ) =>
    if a < 2 ^ (K - 1) then (a : ℤ) else (a : ℤ) - ((2 ^ K : ℕ) : ℤ)

end Wit
end Elim
end Saari.EqualMass
