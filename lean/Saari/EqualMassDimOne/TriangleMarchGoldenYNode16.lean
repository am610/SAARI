import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `16` of the golden march, `(h0, w0) = (2, 1)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode16 : okYn 2 1 = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
