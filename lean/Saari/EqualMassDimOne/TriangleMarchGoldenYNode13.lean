import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `13` of the golden march, `(h0, w0) = (1, -2)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode13 : okYn 1 (-2) = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
