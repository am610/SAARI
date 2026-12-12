import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `8` of the golden march, `(h0, w0) = (-3, 0)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 25600000 in
theorem gnode08 : okYn (-3) 0 = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
