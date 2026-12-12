import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `7` of the golden march, `(h0, w0) = (2, 0)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode07 : okYn 2 0 = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
