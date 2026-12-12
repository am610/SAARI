import Saari.EqualMassDimOne.TriangleMarchIndepYDefs

/-! Equal-Mass: fast value walk `2` of the independent march, `(h0, w0) = (-2, 0)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.IndepMarch

set_option maxHeartbeats 25600000 in
theorem ynode02 : okYn (-2) 0 = true := by decide +kernel

end Saari.EqualMass.RP.IndepMarch
