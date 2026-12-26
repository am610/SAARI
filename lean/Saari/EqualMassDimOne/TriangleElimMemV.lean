import Saari.EqualMassDimOne.TriangleElimMemP3
import Saari.EqualMassDimOne.TriangleElimMemP4a
import Saari.EqualMassDimOne.TriangleElimMemP4b
import Saari.EqualMassDimOne.TriangleElimMemP4c
import Saari.EqualMassDimOne.TriangleElimMemP5a
import Saari.EqualMassDimOne.TriangleElimMemP5b
import Saari.EqualMassDimOne.TriangleElimMemP5c

/-! # Equal-Mass, dimension one: independent profile, the packed resultants from the products `X_k` -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

set_option maxRecDepth 1000000

theorem lenC3 : lenC prof iyS 3 = true := by decide +kernel

theorem Vx3 : Vx prof ix 3 = VF prof iyS 3 := by
  refine Vx_eq lenC3 (Finset.Icc (-4) 4) (by decide) fun x hx => ?_
  rw [Finset.mem_Icc] at hx
  obtain ⟨h1, h2⟩ := hx
  interval_cases x
  · exact pt3_m4
  · exact pt3_m3
  · exact pt3_m2
  · exact pt3_m1
  · exact pt3_p0
  · exact pt3_p1
  · exact pt3_p2
  · exact pt3_p3
  · exact pt3_p4

theorem lenC4 : lenC prof iyS 4 = true := by decide +kernel

theorem Vx4 : Vx prof ix 4 = VF prof iyS 4 := by
  refine Vx_eq lenC4 (Finset.Icc (-7) 7) (by decide) fun x hx => ?_
  rw [Finset.mem_Icc] at hx
  obtain ⟨h1, h2⟩ := hx
  interval_cases x
  · exact pt4_m7
  · exact pt4_m6
  · exact pt4_m5
  · exact pt4_m4
  · exact pt4_m3
  · exact pt4_m2
  · exact pt4_m1
  · exact pt4_p0
  · exact pt4_p1
  · exact pt4_p2
  · exact pt4_p3
  · exact pt4_p4
  · exact pt4_p5
  · exact pt4_p6
  · exact pt4_p7

theorem lenC5 : lenC prof iyS 5 = true := by decide +kernel

theorem Vx5 : Vx prof ix 5 = VF prof iyS 5 := by
  refine Vx_eq lenC5 (Finset.Icc (-7) 7) (by decide) fun x hx => ?_
  rw [Finset.mem_Icc] at hx
  obtain ⟨h1, h2⟩ := hx
  interval_cases x
  · exact pt5_m7
  · exact pt5_m6
  · exact pt5_m5
  · exact pt5_m4
  · exact pt5_m3
  · exact pt5_m2
  · exact pt5_m1
  · exact pt5_p0
  · exact pt5_p1
  · exact pt5_p2
  · exact pt5_p3
  · exact pt5_p4
  · exact pt5_p5
  · exact pt5_p6
  · exact pt5_p7

end IndepData
end Elim
end Saari.EqualMass
