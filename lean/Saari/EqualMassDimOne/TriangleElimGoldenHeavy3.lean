import Saari.EqualMassDimOne.TriangleElimGoldenData

/-! # Equal-Mass, item 3: golden profile, kernel checks for `G_3` (generated) -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy3 : prof.heavy 3 = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
