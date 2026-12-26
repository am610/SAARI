import Saari.EqualMassDimOne.TriangleElimPts
import Saari.EqualMassDimOne.TriangleElimIndepFastData

/-! # Equal-Mass, dimension one: independent profile, parameters of the heavy checks with products of
short numbers -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

/-- The fast data with distinguishable rows (`Mem.saltL`). -/
def iyS : FX := { iy with pl := fun m => saltL (iy.pl m) }

lemma iyS_eq : iyS = iy := by
  show ({ iy with pl := fun m => saltL (iy.pl m) } : FX) = iy
  simp only [saltL_eq]

end IndepData
end Elim
end Saari.EqualMass
