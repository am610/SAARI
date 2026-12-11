/-
Dimension three, fast certificate: the single kernel computation.
-/
import Saari.EqualMassDimThree.FastGen
set_option maxRecDepth 100000
namespace Saari.EqualMass
namespace Fast

/-- The packed `430 × 430` matrix has `430` pivots modulo `11`. -/
theorem cert430 :
    elimChk 11 23 430 430 4 4 19 (orcMk 11 23 430 430 26) (bigM 23) = true := by
  decide +kernel

end Fast
end Saari.EqualMass
