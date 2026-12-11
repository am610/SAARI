import Saari.EqualMassDimOne.TriangleMarchIndepYDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Equal-Mass: fast value walk `25` of the independent march, `(h0, w0) = (3, -1)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.IndepMarch

set_option maxHeartbeats 0 in
theorem ynode25 : okYn 3 (-1) = true := by decide +kernel

end Saari.EqualMass.RP.IndepMarch
