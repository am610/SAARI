import Saari.EqualMassDimOne.TriangleMarchIndepOkR
import Saari.EqualMassDimOne.TriangleMarchIndepLit

/-!
# Equal-Mass: the node runs of the independent march with packed `F` literals (`0 sorry`)

`okW h0 w0`: the strict node check `NC.checkW` of `IndepMarch.prog` at `(h0, w0)` with the packed
handler `NC.litFh` for the four registers holding `F_2, …, F_5` (read from the shared module
`FDataIndep`, never unpacked to lists).  `trace_of_okW`: a successful run gives a `Trace` of the
program at every root of `P`.  `F2ok … F5ok`: the node-independent checks of the packed literals.
-/

namespace Saari.EqualMass
namespace RP
namespace IndepMarch

open NC

def fl2 : FL := ⟨FDataIndep.F2, 40, Int.ofNat (2 ^ 194)⟩
def fl3 : FL := ⟨FDataIndep.F3, 52, Int.ofNat (2 ^ 253)⟩
def fl4 : FL := ⟨FDataIndep.F4, 77, Int.ofNat (2 ^ 382)⟩
def fl5 : FL := ⟨FDataIndep.F5, 89, Int.ofNat (2 ^ 441)⟩

/-- The registers of the packed literals. -/
def flF (r : ℕ) : Option FL :=
  if r = 50 then some fl2 else if r = 51 then some fl3 else if r = 52 then some fl4
  else if r = 53 then some fl5 else none

set_option maxHeartbeats 25600000 in
theorem F2ok : plitOK fl2 = true := by decide +kernel
set_option maxHeartbeats 25600000 in
theorem F3ok : plitOK fl3 = true := by decide +kernel
set_option maxHeartbeats 25600000 in
theorem F4ok : plitOK fl4 = true := by decide +kernel
set_option maxHeartbeats 25600000 in
theorem F5ok : plitOK fl5 = true := by decide +kernel

theorem flF_ok (r : ℕ) (f : FL) (h : flF r = some f) :
    plitOK f = true ∧ prog[r]? = some (.lit (scaleQ 9 (unpackLit f.pl))) := by
  unfold flF at h
  split_ifs at h with h1 h2 h3 h4
  · cases h; subst h1; exact ⟨F2ok, prog_big 0 _ rfl⟩
  · cases h; subst h2; exact ⟨F3ok, prog_big 1 _ rfl⟩
  · cases h; subst h3; exact ⟨F4ok, prog_big 2 _ rfl⟩
  · cases h; subst h4; exact ⟨F5ok, prog_big 3 _ rfl⟩


/-- The strict kernel check of the program at the node `(h0, w0)`. -/
def okW (h0 w0 : ℤ) : Bool := NC.checkW 464 26 138 12 304 Pl Sl h0 w0 (litFh flF) prog hs

theorem trace_of_okW {h0 w0 : ℤ} (h : okW h0 w0 = true) {K : Type*} [CommRing K] (x q : K)
    (hx : evL1 x Pl = 0) : ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  checkG_sound_F flF_ok (checkW_checkG h) x q hx

end IndepMarch
end RP
end Saari.EqualMass
