import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel check with products of short numbers (slices of `G_4`, coefficient certificates `k < 7`) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem splitA4 : partS prof iyS (Vx prof ix 4) 4 = true := by decide +kernel

theorem splitK4a : partK prof ix iyS (Vx prof ix 4) 4 0 7 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
