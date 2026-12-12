import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `25` of the golden march, `(h0, w0) = (3, -1)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode25 : okYn 3 (-1) = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
