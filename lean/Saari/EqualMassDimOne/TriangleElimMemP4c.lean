import Saari.EqualMassDimOne.TriangleElimMemData

/-! # Equal-Mass, dimension one: independent profile, kernel checks of `G_4 = ∑ X_k h^k` at `h = 3, …, 7` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000
-- One theorem at a time: each needs up to 16 GB.
set_option Elab.async false

theorem pt4_p3 : ptC prof ix iyS 4 3 = true := by decide +kernel

theorem pt4_p4 : ptC prof ix iyS 4 4 = true := by decide +kernel

theorem pt4_p5 : ptC prof ix iyS 4 5 = true := by decide +kernel

theorem pt4_p6 : ptC prof ix iyS 4 6 = true := by decide +kernel

theorem pt4_p7 : ptC prof ix iyS 4 7 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
