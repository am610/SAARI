import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel check with products of short numbers (power tables, slices of `G_3`, all its coefficient certificates) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem splitT : chkTallS prof ix = true := by decide +kernel

theorem splitA3 : partS prof iyS (Vx prof ix 3) 3 = true := by decide +kernel

theorem splitK3 : partK prof ix iyS (Vx prof ix 3) 3 0 9 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
