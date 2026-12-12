import Saari.EqualMassDimOne.TriangleMarchGoldenYGlue
import Saari.EqualMassDimOne.TriangleMarchGoldenYLitY

/-!
# Equal-Mass: node runs of the golden march (`0 sorry`)

`fl2 … fl5`: the packed literals `F_2, …, F_5` of `Elim.GoldenData.Fp` with their supplied bounds;
`F2ok … F5ok`: their node-independent checks.  `litBT`: node-independent bounds of the literal
registers; `okB_true`: the bound walk of the program (ONE kernel check for all nodes).
`okYn h0 w0`: the fast value walk at a node (`GY.okYn`, the degree-two copy of the node checker,
`L = 260`, `D = 8`, `H = 97`); `trace_of_okYn`: a successful value walk gives a `Trace`.

This module was produced mechanically from data computed by external computer algebra; everything
in it is checked here by the kernel.
-/

set_option maxRecDepth 100000
-- sequential elaboration: one kernel check at a time, few threads
set_option Elab.async false

namespace Saari.EqualMass
namespace RP
namespace GoldenY

open GC

def fl2 : FL := ⟨Elim.GoldenData.Fp.getD 0 (0, []), 40, Int.ofNat (2 ^ 105)⟩
def fl3 : FL := ⟨Elim.GoldenData.Fp.getD 1 (0, []), 52, Int.ofNat (2 ^ 138)⟩
def fl4 : FL := ⟨Elim.GoldenData.Fp.getD 2 (0, []), 77, Int.ofNat (2 ^ 207)⟩
def fl5 : FL := ⟨Elim.GoldenData.Fp.getD 3 (0, []), 88, Int.ofNat (2 ^ 239)⟩

/-- The registers of the packed literals. -/
def flF (r : ℕ) : Option FL :=
  if r = 53 then some fl2 else if r = 54 then some fl3 else if r = 55 then some fl4
  else if r = 56 then some fl5 else none

set_option maxHeartbeats 51200000 in
theorem F2ok : plitOK fl2 = true := by decide +kernel
set_option maxHeartbeats 51200000 in
theorem F3ok : plitOK fl3 = true := by decide +kernel
set_option maxHeartbeats 51200000 in
theorem F4ok : plitOK fl4 = true := by decide +kernel
set_option maxHeartbeats 51200000 in
theorem F5ok : plitOK fl5 = true := by decide +kernel

theorem flF_ok (r : ℕ) (f : FL) (h : flF r = some f) :
    plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 1 (unpackLit f.pl))) := by
  unfold flF at h
  split_ifs at h with h1 h2 h3 h4
  · cases h; subst h1; exact ⟨F2ok, prog_big 0 _ rfl⟩
  · cases h; subst h2; exact ⟨F3ok, prog_big 1 _ rfl⟩
  · cases h; subst h3; exact ⟨F4ok, prog_big 2 _ rfl⟩
  · cases h; subst h4; exact ⟨F5ok, prog_big 3 _ rfl⟩

/-- `α`-length, `q`-length and bits of the literal registers (maximum over the nodes). -/
def lbT : List (ℕ × ℕ × ℕ) := [(1,1,2),(1,1,2),(1,1,3),(1,1,3),(1,1,3),(1,2,1),(1,2,1),(2,2,1),(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,5,4),(1,1,1),(2,2,1),(1,3,1),(2,2,1),(1,3,1),(2,2,1),(1,3,2),(2,3,1),(1,5,1),(2,3,2),(1,5,3),(2,5,4),(1,9,7),(1,1,2),(2,1,2),(2,1,1),(2,1,2),(2,1,3),(2,1,4),(2,1,1),(2,1,1),(2,1,1),(1,1,1),(2,4,8),(2,5,4),(2,3,1),(2,3,1),(1,1,1),(2,5,2),(2,5,2),(1,1,1),(2,5,3),(2,4,10),(2,21,30),(2,21,30),(2,21,28),(1,1,59),(1,1,78),(1,1,115),(1,1,132),(2,40,112),(2,52,145),(2,77,218),(2,88,250)]

/-- Node-independent bound of the literal of register `r`. -/
def litBT (r : ℕ) (a : Lit) : Bnd :=
  if r < 57 then
    match lbT.getD r (0, 0, 0) with
    | (dq, dh, t) => ⟨dq, 8 * dh, 1, Int.ofNat (2 ^ t)⟩
  else litBndF 8 [specRows 0 0 a]

set_option maxHeartbeats 51200000 in
theorem okB_true : okB 260 8 97 132 Pl litBT prog hs = true := by decide +kernel

/-- The fast value walk of the program at the node `(h0, w0)`. -/
noncomputable def okYn (h0 w0 : ℤ) : Bool :=
  GY.okYn 260 8 97 10 132 Pl Sl h0 w0 litBT (GY.litFh3 flF) (lits ++ flits) codes hs

theorem trace_of_okYn {h0 w0 : ℤ} (h : okYn h0 w0 = true) {K : Type*} [CommRing K] (x q : K)
    (hx : evL1 x Pl = 0) : ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  GY.trace_of_split3 flF_ok (GY.okZ_of_okYn h) okB_true x q hx

end GoldenY
end RP
end Saari.EqualMass
