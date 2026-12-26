import Saari.EqualMassDimOne.TriangleElimSplit
import Saari.EqualMassDimOne.TriangleElimIndepCert

/-!
# Equal-Mass, dimension one: unpacking the stored quotients (plain computation)

`unA` spreads digits stored at `t` bits to slots of `L` bits.  Nothing is proved about it: its value
is certified afterwards (`Prof.chkK`).
-/

namespace Saari.EqualMass
namespace Elim
namespace Wit
open Split Cert

/-- Spread `2^e` digits of `t` bits to slots of `L` bits, by halving. -/
def spr (t L : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | e + 1, x => fcN e x fun x =>
    bif Nat.beq x 0 then 0 else
      spr t L e (x &&& (1 <<< (t * 2 ^ e) - 1)) + spr t L e (x >>> (t * 2 ^ e)) <<< (L * 2 ^ e)

/-- The components with `n ≤ 256` digits of `t` bits (offset `2^(t-1)`), at slots of `L` bits. -/
def unA (t L n : ℕ) (rows : List ℕ) : List ℤ :=
  fcN 0 (gs L n <<< (t - 1)) fun o => rows.map fun x => ((spr t L 8 x : ℕ) : ℤ) - ((o : ℕ) : ℤ)

end Wit
end Elim
end Saari.EqualMass
