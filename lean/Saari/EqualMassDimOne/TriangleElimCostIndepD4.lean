import Saari.EqualMassDimOne.TriangleElimCostIndep

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: independent profile, truncated-series reduced determinants of
the pair `(G_3, G_4)` at the 12 roots modulo 389 -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData

set_option maxRecDepth 1000000

theorem dS4_0 : dS4 0 ((indepCopF 0).map (173 * ·)) = true := by decide +kernel
theorem dS4_1 : dS4 1 ((indepCopF 1).map (173 * ·)) = true := by decide +kernel
theorem dS4_2 : dS4 2 ((indepCopF 2).map (173 * ·)) = true := by decide +kernel
theorem dS4_3 : dS4 3 ((indepCopF 3).map (173 * ·)) = true := by decide +kernel
theorem dS4_4 : dS4 4 ((indepCopF 4).map (173 * ·)) = true := by decide +kernel
theorem dS4_5 : dS4 5 ((indepCopF 5).map (173 * ·)) = true := by decide +kernel
theorem dS4_6 : dS4 6 ((indepCopF 6).map (173 * ·)) = true := by decide +kernel
theorem dS4_7 : dS4 7 ((indepCopF 7).map (173 * ·)) = true := by decide +kernel
theorem dS4_8 : dS4 8 ((indepCopF 8).map (173 * ·)) = true := by decide +kernel
theorem dS4_9 : dS4 9 ((indepCopF 9).map (173 * ·)) = true := by decide +kernel
theorem dS4_10 : dS4 10 ((indepCopF 10).map (173 * ·)) = true := by decide +kernel
theorem dS4_11 : dS4 11 ((indepCopF 11).map (173 * ·)) = true := by decide +kernel

theorem dS4_all (t : Fin 12) : dS4 t ((indepCopF t).map (173 * ·)) = true := by
  fin_cases t
  · exact dS4_0
  · exact dS4_1
  · exact dS4_2
  · exact dS4_3
  · exact dS4_4
  · exact dS4_5
  · exact dS4_6
  · exact dS4_7
  · exact dS4_8
  · exact dS4_9
  · exact dS4_10
  · exact dS4_11

end IndepData
end Elim
end Saari.EqualMass
