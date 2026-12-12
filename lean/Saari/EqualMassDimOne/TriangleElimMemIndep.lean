import Saari.EqualMassDimOne.TriangleElimMemHeavy
import Saari.EqualMassDimOne.TriangleElimCostIndepD4
import Saari.EqualMassDimOne.TriangleElimCostIndepD5

/-!
# Equal-Mass, dimension one: the independent elimination link (memory-bounded heavy checks)

Drop-in replacement of `…TriangleElimIndep`: the same theorem
`indepElimLink_of_FVanish : IndepFVanish K → IndepElimLink K`, with the heavy checks of the three
resultants evaluated on single natural numbers (`Saari.EqualMassDimOne.TriangleElimMem*`).
-/

namespace Saari.EqualMass
namespace Elim
open IndepData

/-- **The independent elimination link** from the march link. -/
theorem indepElimLink_of_FVanish {K : Type*} [Field K] [CharZero K] (H : IndepFVanish K) :
    FiniteInertialLaurentModel.IndepElimLink K :=
  indepElimLink_of_checksS heavy3M heavy4M heavy5M dS4_all dS5_all H

end Elim
end Saari.EqualMass
