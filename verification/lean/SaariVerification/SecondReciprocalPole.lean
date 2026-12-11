import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Push

namespace SaariVerification

open scoped BigOperators

/-- A regular finite sum with one polar term has another polar term. -/
theorem exists_second_pole_of_sum_regular {ι R : Type*} [Fintype ι] [Ring R]
    (B : Subring R) (w : ι → R) (hSum : (∑ i, w i) ∈ B) (a : ι) (ha : w a ∉ B) :
    ∃ b, b ≠ a ∧ w b ∉ B := by
  classical
  apply Classical.byContradiction
  intro h
  push_neg at h
  have hRest : (∑ i ∈ Finset.univ.erase a, w i) ∈ B :=
    B.sum_mem (fun i hi => h i (Finset.mem_erase.mp hi).1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hSum
  have he := B.sub_mem hSum hRest
  rw [add_sub_cancel_left] at he
  exact ha he

end SaariVerification
