import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel check with products of short numbers (coefficient certificates of `G_5`, `7 ≤ k`) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem splitK5b : partK prof ix iyS (Vx prof ix 5) 5 7 8 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
