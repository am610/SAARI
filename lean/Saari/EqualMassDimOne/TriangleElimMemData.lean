import Saari.EqualMassDimOne.TriangleElimMemChk
import Saari.EqualMassDimOne.TriangleElimMemWit
import Saari.EqualMassDimOne.TriangleElimIndepFastData

/-! # Equal-Mass, dimension one: independent profile, parameters of the heavy checks on natural
numbers -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

/-- The fast data with distinguishable rows (`Mem.saltL`). -/
def iyS : FX := { iy with pl := fun m => saltL (iy.pl m) }

lemma iyS_eq : iyS = iy := by
  show ({ iy with pl := fun m => saltL (iy.pl m) } : FX) = iy
  simp only [saltL_eq]

/-- Slot widths, size exponents of the leaves and the exponent `w` (`16^12 = 2^48`). -/
def qm : MP where
  s := fun j => prof.L * prof.D * (prof.dh j + 1)
  o := fun m i => prof.L * (iy.bq m i + prof.D * (iy.bh m i - 1)) + iy.bm m i
  w := 48

/-- The quotient witness of `ix`, with digits packed by pairing. -/
def azk (j k : ℕ) (ds : List (List ℤ)) (cz : List ℤ) : List ℤ :=
  azK prof.P (prof.L * prof.lenA j k) (prof.L * prof.v j k 0) ds.tail cz

lemma azk_eq (j k : ℕ) (ds : List (List ℤ)) (cz : List ℤ) : azk j k ds cz = ix.az j k ds cz :=
  azK_eq _ _ _ _ _

end IndepData
end Elim
end Saari.EqualMass
