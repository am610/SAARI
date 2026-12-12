import Saari.EqualMassDimOne.TriangleElimGoldenData

/-! # Equal-Mass, dimension one: golden profile, kernel checks for `G_3` (module produced mechanically) -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy3 : prof.heavy 3 = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
