import Saari.EqualMassDimOne.TriangleElimMemK3
import Saari.EqualMassDimOne.TriangleElimMemK4a
import Saari.EqualMassDimOne.TriangleElimMemK4b
import Saari.EqualMassDimOne.TriangleElimMemK5a
import Saari.EqualMassDimOne.TriangleElimMemK5b

/-! # Equal-Mass, dimension one: independent profile, the heavy checks from the kernel checks on
natural numbers

Same statements as `heavy3`, `heavy4`, `heavy5` of `…TriangleElimIndepHeavy3/4/5`. -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast Mem

theorem chkT_allM : chkTall prof ix = true := by
  have h := memTAK3
  simp only [Bool.and_eq_true, iyS_eq] at h
  exact chkTall_of h.1.1

theorem heavy3M : prof.heavyI ix 3 = true := by
  have h := memTAK3
  simp only [Bool.and_eq_true, iyS_eq] at h
  have h9 : prof.dh 3 + 1 = 9 := rfl
  exact heavyI_of_mem hFy azk_eq h.1.2 chkT_allM fun k hk =>
    memK_spec h.2 k (Nat.zero_le _) (by omega)

theorem heavy4M : prof.heavyI ix 4 = true := by
  have h := memAK4
  simp only [Bool.and_eq_true, iyS_eq] at h
  have h15 : prof.dh 4 + 1 = 15 := rfl
  refine heavyI_of_mem hFy azk_eq h.1 chkT_allM fun k hk => ?_
  by_cases hk' : k < 7
  · exact memK_spec h.2 k (Nat.zero_le _) (by omega)
  · exact memK_spec (iyS_eq ▸ memK4b) k (by omega) (by omega)

theorem heavy5M : prof.heavyI ix 5 = true := by
  have h := memAK5
  simp only [Bool.and_eq_true, iyS_eq] at h
  have h15 : prof.dh 5 + 1 = 15 := rfl
  refine heavyI_of_mem hFy azk_eq h.1 chkT_allM fun k hk => ?_
  by_cases hk' : k < 7
  · exact memK_spec h.2 k (Nat.zero_le _) (by omega)
  · exact memK_spec (iyS_eq ▸ memK5b) k (by omega) (by omega)

end IndepData
end Elim
end Saari.EqualMass
