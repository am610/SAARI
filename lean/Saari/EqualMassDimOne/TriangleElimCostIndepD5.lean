import Saari.EqualMassDimOne.TriangleElimCostIndep

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Equal-Mass, item 3: independent profile, truncated-series reduced determinants of
the pair `(G_3, G_5)` at the 12 roots modulo 389 -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData

set_option maxRecDepth 1000000

theorem dS5_0 : dS5 0 ((indepCopG 0).map (382 * ·)) = true := by decide +kernel
theorem dS5_1 : dS5 1 ((indepCopG 1).map (382 * ·)) = true := by decide +kernel
theorem dS5_2 : dS5 2 ((indepCopG 2).map (382 * ·)) = true := by decide +kernel
theorem dS5_3 : dS5 3 ((indepCopG 3).map (382 * ·)) = true := by decide +kernel
theorem dS5_4 : dS5 4 ((indepCopG 4).map (382 * ·)) = true := by decide +kernel
theorem dS5_5 : dS5 5 ((indepCopG 5).map (382 * ·)) = true := by decide +kernel
theorem dS5_6 : dS5 6 ((indepCopG 6).map (382 * ·)) = true := by decide +kernel
theorem dS5_7 : dS5 7 ((indepCopG 7).map (382 * ·)) = true := by decide +kernel
theorem dS5_8 : dS5 8 ((indepCopG 8).map (382 * ·)) = true := by decide +kernel
theorem dS5_9 : dS5 9 ((indepCopG 9).map (382 * ·)) = true := by decide +kernel
theorem dS5_10 : dS5 10 ((indepCopG 10).map (382 * ·)) = true := by decide +kernel
theorem dS5_11 : dS5 11 ((indepCopG 11).map (382 * ·)) = true := by decide +kernel

theorem dS5_all (t : Fin 12) : dS5 t ((indepCopG t).map (382 * ·)) = true := by
  fin_cases t
  · exact dS5_0
  · exact dS5_1
  · exact dS5_2
  · exact dS5_3
  · exact dS5_4
  · exact dS5_5
  · exact dS5_6
  · exact dS5_7
  · exact dS5_8
  · exact dS5_9
  · exact dS5_10
  · exact dS5_11

end IndepData
end Elim
end Saari.EqualMass
