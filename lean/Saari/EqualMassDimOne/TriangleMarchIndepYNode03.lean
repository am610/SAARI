import Saari.EqualMassDimOne.TriangleMarchIndepYDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Equal-Mass: fast value walk `3` of the independent march, `(h0, w0) = (-1, -1)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.IndepMarch

set_option maxHeartbeats 0 in
theorem ynode03 : okYn (-1) (-1) = true := by decide +kernel

end Saari.EqualMass.RP.IndepMarch
