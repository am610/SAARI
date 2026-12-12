import Saari.EqualMassDimOne.TriangleElimMem
import Saari.EqualMassDimOne.TriangleElimIndepWit

/-!
# Equal-Mass, dimension one: the quotient witness with digits packed by pairing

`azK = Wit.azW`: the same computation, with the digit lists packed by `Mem.pkT` (repeated pairing)
instead of the linear accumulation `Wit.pk`, which halves the size of the intermediate values of
every product.
-/

namespace Saari.EqualMass
namespace Elim
namespace Mem
open Fast Wit

lemma pk_eq (s : ℕ) : ∀ (l : List ℕ) (sh acc : ℕ), pk s l sh acc = acc + evN s l * 2 ^ sh
  | [], _, _ => by simp [pk, evN]
  | c :: cs, sh, acc => by
    rw [pk, pk_eq s cs, evN, Nat.shiftLeft_eq, pow_add]
    ring

/-- `Wit.pmul` with packing by pairing. -/
def pmulK (d s pm o m : ℕ) (a b : List ℕ) : List ℕ :=
  let r := (pkT a.length s a * pkT b.length s b) % pm
  dgt s m d (if 2 * r < pm then r + o else r + o - pm)

lemma pmulK_eq : pmulK = pmul := by
  funext d s pm o m a b
  simp only [pmulK, pmul, pkT_eq, pk_eq, pow_zero, mul_one, zero_add]

/-- `Wit.nwt` with `pmulK`. -/
def nwtK (P : List ℤ) (D : List ℕ) (K : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, x => x
  | f + 1, k, x =>
    if K ≤ k then x else
      let k' := min (2 * k) K
      let s := 2 * k' + 32
      let pm := Pm P s
      let o := Of P.length s
      let m := 2 ^ k' - 1
      let t := pmulK P.length s pm o m (D.map (· &&& m)) x
      nwtK P D K f k' (pmulK P.length s pm o m x (tm (m + 1) m t))

lemma nwtK_eq (P : List ℤ) (D : List ℕ) (K : ℕ) : ∀ (f k : ℕ) (x : List ℕ),
    nwtK P D K f k x = nwt P D K f k x
  | 0, _, _ => rfl
  | f + 1, k, x => by
    rw [nwtK, nwt]
    simp only [pmulK_eq, nwtK_eq P D K f]

/-- `Wit.azW` with `pmulK`. -/
def azK (P : List ℤ) (K sh : ℕ) (ds : List (List ℤ)) (cz : List ℤ) : List ℤ :=
  let d := P.length
  let s := 2 * K + 32
  let pm := Pm P s
  let o := Of d s
  let m := 2 ^ K - 1
  let D := prodL (pmulK d s pm o m) (ds.map fun l => l.map fun c => (c % ((2 ^ K : ℕ) : ℤ)).toNat)
  let p1 := pmulK d 34 (Pm P 34) (Of d 34) 1
  let u := D.map (· &&& 1)
  let u3 := p1 (p1 u u) u
  let u6 := p1 u3 u3
  let x := nwtK P D K 64 1 (p1 (p1 u6 u6) u)
  let c := cz.map fun c => ((c / ((2 ^ sh : ℕ) : ℤ)) % ((2 ^ K : ℕ) : ℤ)).toNat
  (pmulK d s pm o m c x).map fun (a : ℕ) =>
    if a < 2 ^ (K - 1) then (a : ℤ) else (a : ℤ) - ((2 ^ K : ℕ) : ℤ)

theorem azK_eq (P : List ℤ) (K sh : ℕ) (ds : List (List ℤ)) (cz : List ℤ) :
    azK P K sh ds cz = azW P K sh ds cz := by
  simp only [azK, azW, pmulK_eq, nwtK_eq]

end Mem
end Elim
end Saari.EqualMass
