import Saari.EqualMassDimOne.TriangleMarchIndepNodeDefs
import Saari.EqualMassDimOne.TriangleMarchIndepLitFast

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass: split node runs of the independent march (`0 sorry`)

`litBT`: node-independent bounds of the literal registers (the table `lbT` for the `54` generic
literals: `α`-length, `q`-length, bits; the integer constants of the program bound themselves).
`okB_true`: the bound walk of the program (ONE kernel check for all nodes).
`okZn h0 w0`: the value walk at a node; `trace_of_okZn`: a successful value walk gives a `Trace`.
-/

set_option maxRecDepth 100000

namespace Saari.EqualMass
namespace RP
namespace IndepMarch

open NC

def lbT : List (ℕ × ℕ × ℕ) := [(1,1,2),(1,1,2),(1,1,3),(1,1,3),(1,1,3),(1,2,1),(1,2,1),(12,2,9),(12,3,9),(12,3,9),(12,3,10),(12,5,12),(1,1,1),(12,12,17),(1,13,13),(12,23,17),(1,25,13),(12,23,26),(1,25,25),(12,23,28),(1,25,25),(12,45,59),(1,49,59),(1,1,2),(12,1,10),(12,1,10),(12,1,11),(12,1,11),(12,1,11),(12,1,12),(1,1,1),(2,1,1),(2,1,1),(12,4,17),(12,5,13),(12,3,9),(12,3,9),(1,1,1),(12,5,11),(12,5,11),(1,1,1),(12,5,13),(12,4,16),(12,21,53),(12,21,54),(12,21,53),(1,1,99),(1,1,127),(1,1,186),(1,1,214),(12,40,201),(12,52,260),(12,77,393),(12,89,452)]

/-- Node-independent bound of the literal of register `r`. -/
def litBT (r : ℕ) (a : Lit) : Bnd :=
  if r < 54 then
    match lbT.getD r (0, 0, 0) with
    | (dq, dh, t) => ⟨dq, 26 * dh, 1, Int.ofNat (2 ^ t)⟩
  else litBndF 26 [specRows 0 0 a]

set_option maxHeartbeats 0 in
theorem okB_true : okB 464 26 138 304 Pl litBT prog hs = true := by decide +kernel

/-- The value walk of the program at the node `(h0, w0)`. -/
def okZn (h0 w0 : ℤ) : Bool := okZ 464 26 138 12 304 Pl Sl h0 w0 litBT (litFh2 flF) prog hs

theorem trace_of_okZn {h0 w0 : ℤ} (h : okZn h0 w0 = true) {K : Type*} [CommRing K] (x q : K)
    (hx : evL1 x Pl = 0) : ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  trace_of_split2 flF_ok h okB_true x q hx

end IndepMarch
end RP
end Saari.EqualMass
