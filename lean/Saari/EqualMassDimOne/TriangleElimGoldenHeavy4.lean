import Saari.EqualMassDimOne.TriangleElimGoldenData

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: golden profile, kernel checks for `G_4` (generated) -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy4 : prof.heavy 4 = true := by decide +kernel

end GoldenData
end Elim
end Saari.EqualMass
