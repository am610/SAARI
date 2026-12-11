import Saari.EqualMassDimOne.TriangleElimMemData

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: independent profile, kernel check on natural numbers (resultant `G_5`, coefficient certificates `k < 7`) -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

set_option maxRecDepth 1000000

theorem memAK5 :
    (memA prof iyS qm 5 && memK prof ix iyS qm azk 5 0 7) = true := by decide +kernel

end IndepData
end Elim
end Saari.EqualMass
