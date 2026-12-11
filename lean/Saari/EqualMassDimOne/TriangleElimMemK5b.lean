import Saari.EqualMassDimOne.TriangleElimMemData

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: independent profile, kernel check on natural numbers (coefficient certificates `7 ≤ k < 15` of `G_5`) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

set_option maxRecDepth 1000000

theorem memK5b :
    memK prof ix iyS qm azk 5 7 8 = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
