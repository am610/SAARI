import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel checks of `G_5 = ∑ X_k h^k` at `h = -2, …, 2` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem pt5_m2 : ptC prof ix iyS 5 (-2) = true := by decide +kernel

theorem pt5_m1 : ptC prof ix iyS 5 (-1) = true := by decide +kernel

theorem pt5_p0 : ptC prof ix iyS 5 0 = true := by decide +kernel

theorem pt5_p1 : ptC prof ix iyS 5 1 = true := by decide +kernel

theorem pt5_p2 : ptC prof ix iyS 5 2 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
