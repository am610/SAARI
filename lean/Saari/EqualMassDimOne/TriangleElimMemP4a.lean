import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel checks of `G_4 = ∑ X_k h^k` at `h = -7, …, -3` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem pt4_m7 : ptC prof ix iyS 4 (-7) = true := by decide +kernel

theorem pt4_m6 : ptC prof ix iyS 4 (-6) = true := by decide +kernel

theorem pt4_m5 : ptC prof ix iyS 4 (-5) = true := by decide +kernel

theorem pt4_m4 : ptC prof ix iyS 4 (-4) = true := by decide +kernel

theorem pt4_m3 : ptC prof ix iyS 4 (-3) = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
