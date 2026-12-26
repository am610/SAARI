import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel checks of `G_3 = ∑ X_k h^k` at `h = -4, …, 4` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem pt3_m4 : ptC prof ix iyS 3 (-4) = true := by decide +kernel

theorem pt3_m3 : ptC prof ix iyS 3 (-3) = true := by decide +kernel

theorem pt3_m2 : ptC prof ix iyS 3 (-2) = true := by decide +kernel

theorem pt3_m1 : ptC prof ix iyS 3 (-1) = true := by decide +kernel

theorem pt3_p0 : ptC prof ix iyS 3 0 = true := by decide +kernel

theorem pt3_p1 : ptC prof ix iyS 3 1 = true := by decide +kernel

theorem pt3_p2 : ptC prof ix iyS 3 2 = true := by decide +kernel

theorem pt3_p3 : ptC prof ix iyS 3 3 = true := by decide +kernel

theorem pt3_p4 : ptC prof ix iyS 3 4 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
