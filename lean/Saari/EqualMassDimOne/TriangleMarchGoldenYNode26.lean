import Saari.EqualMassDimOne.TriangleMarchGoldenYDefs

/-! Equal-Mass: fast value walk `26` of the golden march, `(h0, w0) = (4, 0)` (`0 sorry`). -/

set_option maxRecDepth 100000

namespace Saari.EqualMass.RP.GoldenY

set_option maxHeartbeats 12800000 in
theorem gnode26 : okYn 4 0 = true := by decide +kernel

end Saari.EqualMass.RP.GoldenY
