import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `22` of the golden march, `(h0, w0) = (-1, -3)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode22 : okYn (-1) (-3) = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
