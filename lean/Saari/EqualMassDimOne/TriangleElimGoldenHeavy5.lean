import Saari.EqualMassDimOne.TriangleElimGoldenData
import Saari.EqualMassDimOne.TriangleElimGoldenSplit

/-! # Equal-Mass, dimension one: golden profile, kernel checks for `G_5`, products of short numbers -/

namespace Saari.EqualMass
namespace Elim
namespace GoldenData

set_option maxRecDepth 1000000

theorem heavy5S : prof.heavyS 2 (3264 * 256) 5 = true := by decide +kernel

theorem heavy5 : prof.heavy 5 = true := (prof.heavyS_eq 2 (3264 * 256) 5).symm.trans heavy5S

end GoldenData
end Elim
end Saari.EqualMass
