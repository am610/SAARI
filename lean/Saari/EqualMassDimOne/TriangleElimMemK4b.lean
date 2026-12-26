import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel check with products of short numbers (coefficient certificates of `G_4`, `7 ≤ k`) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem splitK4b : partK prof ix iyS (Vx prof ix 4) 4 7 8 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
