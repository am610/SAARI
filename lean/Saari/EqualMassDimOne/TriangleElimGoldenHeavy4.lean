import Saari.EqualMassDimOne.TriangleElimGoldenData

/-! # Equal-Mass, dimension one: golden profile, kernel checks for `G_4` (module produced mechanically) -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy4 : prof.heavy 4 = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
