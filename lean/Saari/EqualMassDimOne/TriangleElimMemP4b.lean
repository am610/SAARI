import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel checks of `G_4 = ∑ X_k h^k` at `h = -2, …, 2` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem pt4_m2 : ptC prof ix iyS 4 (-2) = true := by decide +kernel

theorem pt4_m1 : ptC prof ix iyS 4 (-1) = true := by decide +kernel

theorem pt4_p0 : ptC prof ix iyS 4 0 = true := by decide +kernel

theorem pt4_p1 : ptC prof ix iyS 4 1 = true := by decide +kernel

theorem pt4_p2 : ptC prof ix iyS 4 2 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
