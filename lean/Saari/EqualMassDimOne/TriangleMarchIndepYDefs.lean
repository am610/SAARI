import Saari.EqualMassDimOne.TriangleMarchIndepLitY
import Saari.EqualMassDimOne.TriangleMarchIndepSplitDefs

/-!
# Equal-Mass: fast node runs of the independent march (`0 sorry`)

`okYn h0 w0`: the value walk at a node by the kernel-oriented walk `NY.okYn` with the packed
literal handler `NY.litFh3`; `trace_of_okYn`: a successful run gives a `Trace` (with the bound
walk `okB_true` and the literal checks `flF_ok`, both node independent).
-/

namespace Saari.EqualMass
namespace RP
namespace IndepMarch

open NC

/-- The fast value walk of the program at the node `(h0, w0)`. -/
noncomputable def okYn (h0 w0 : ℤ) : Bool :=
  NY.okYn 464 26 138 12 304 Pl Sl h0 w0 litBT (NY.litFh3 flF) (lits ++ flits) codes hs

theorem trace_of_okYn {h0 w0 : ℤ} (h : okYn h0 w0 = true) {K : Type*} [CommRing K] (x q : K)
    (hx : evL1 x Pl = 0) : ∃ kv : ℕ → K, Trace x q (h0 : K) (w0 : K) prog kv :=
  NY.trace_of_split3 flF_ok (NY.okZ_of_okYn h) okB_true x q hx

end IndepMarch
end RP
end Saari.EqualMass
