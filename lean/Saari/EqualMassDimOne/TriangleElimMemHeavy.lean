import Saari.EqualMassDimOne.TriangleElimMemV
import Saari.EqualMassDimOne.TriangleElimMemK3
import Saari.EqualMassDimOne.TriangleElimMemK4a
import Saari.EqualMassDimOne.TriangleElimMemK4b
import Saari.EqualMassDimOne.TriangleElimMemK5a
import Saari.EqualMassDimOne.TriangleElimMemK5b

/-! # Equal-Mass, dimension one: independent profile, the heavy checks from the kernel checks with
products of short numbers

Same statements as `heavy3`, `heavy4`, `heavy5` of `…TriangleElimIndepHeavy3/4/5`. -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem Split

lemma pos_LD : 0 < prof.L * prof.D := by decide

theorem heavy3M : prof.heavyI ix 3 = true := by
  have hA := splitA3
  have hK := splitK3
  have hV := Vx3
  rw [iyS_eq] at hV hA hK
  have h9 : prof.dh 3 + 1 = 9 := rfl
  exact heavyI_of_split hFy hV hA splitT fun k hk => partK_spec hV pos_LD hK k (Nat.zero_le _) (by omega)

theorem heavy4M : prof.heavyI ix 4 = true := by
  have hA := splitA4
  have ha := splitK4a
  have hb := splitK4b
  have hV := Vx4
  rw [iyS_eq] at hV hA ha hb
  have h15 : prof.dh 4 + 1 = 15 := rfl
  refine heavyI_of_split hFy hV hA splitT fun k hk => ?_
  by_cases hk' : k < 7
  · exact partK_spec hV pos_LD ha k (Nat.zero_le _) (by omega)
  · exact partK_spec hV pos_LD hb k (by omega) (by omega)

theorem heavy5M : prof.heavyI ix 5 = true := by
  have hA := splitA5
  have ha := splitK5a
  have hb := splitK5b
  have hV := Vx5
  rw [iyS_eq] at hV hA ha hb
  have h15 : prof.dh 5 + 1 = 15 := rfl
  refine heavyI_of_split hFy hV hA splitT fun k hk => ?_
  by_cases hk' : k < 7
  · exact partK_spec hV pos_LD ha k (Nat.zero_le _) (by omega)
  · exact partK_spec hV pos_LD hb k (by omega) (by omega)

end IndepData
end Elim
end Saari.EqualMass
