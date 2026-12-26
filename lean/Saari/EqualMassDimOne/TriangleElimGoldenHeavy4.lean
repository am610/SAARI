import Saari.EqualMassDimOne.TriangleElimGoldenData
import Saari.EqualMassDimOne.TriangleElimGoldenSplit

/-! # Equal-Mass, dimension one: golden profile, kernel checks for `G_4`, products of short numbers -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy4S : prof.heavyS 2 (3264 * 256) 4 = true := by decide +kernel

theorem heavy4 : prof.heavy 4 = true := (prof.heavyS_eq 2 (3264 * 256) 4).symm.trans heavy4S

end GoldenData
end Elim
end Saari.EqualMass
