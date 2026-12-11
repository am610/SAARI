import Saari.EqualMassDimOne.TriangleElimMemData

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: independent profile, kernel check on natural numbers (power tables, resultant `G_3`, all its coefficient certificates) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

set_option maxRecDepth 1000000

theorem memTAK3 :
    (chkTallK prof ix qm.w && memA prof iyS qm 3 && memK prof ix iyS qm azk 3 0 9) = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
