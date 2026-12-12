import Saari.EqualMassDimOne.TriangleElimGoldenData

/-! # Equal-Mass, dimension one: golden profile, kernel checks for `G_5` (module produced mechanically) -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy5 : prof.heavy 5 = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
