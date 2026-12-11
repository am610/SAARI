import SaariVerification.FiniteBoundaryGraph
import SaariVerification.FourEdgeLabeling

namespace SaariVerification

/-- The signed lengths on a finite curve boundary determine a body order
    in which its circular equalities match one of the four finite patterns. -/
theorem circular_residue_divisor_patterns {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] [DecidableEq F] (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    {I : k} (hI₀ : I ≠ 0) (hI : (∑ e, r e ^ 2) = algebraMap k F I)
    (hNonconst : ∃ e, r e ∉ (algebraMap k F).range)
    (hThree : 3 ≤ (Finset.univ.filter (fun e => r e = 0)).card) :
    ∃ p : Equiv.Perm (Fin 4),
      let g := EdgeMask.ofCoordinates (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3))
      let h := EdgeMask.ofCoordinates (v (p 0)) (v (p 1)) (v (p 2)) (v (p 3))
      (g, h) ∈ EdgeMask.finiteDivisorPatterns ∨ (h, g) ∈ EdgeMask.finiteDivisorPatterns := by
  obtain ⟨hu, hv, hSum⟩ := circular_residue_block_bounds u v r hSq hI₀ hI hNonconst
  obtain ⟨p, hp⟩ := EdgeMask.finiteDivisorGraph_relabel _ _
    (EdgeMask.ofCoordinates_isPartition (u 0) (u 1) (u 2) (u 3))
    (EdgeMask.ofCoordinates_isPartition (v 0) (v 1) (v 2) (v 3))
    hu hv hSum ((circular_residue_zero_edge_count u v r hSq).symm ▸ hThree)
  exact ⟨p, by simpa only [EdgeMask.relabel_ofCoordinates] using hp⟩

/-- Reindexing changes neither the squared signed length nor the product
    of its two circular differences, even for reversed endpoints. -/
theorem circular_length_equations_reindexed {F : Type*} [Field F]
    (p : Equiv.Perm (Fin 4)) (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2)) (e : Fin 6) :
    r (fourEdgeOrder p e) ^ 2 =
      (u (p (fourPairs e).1) - u (p (fourPairs e).2)) *
      (v (p (fourPairs e).1) - v (p (fourPairs e).2)) := by
  rw [hSq]
  rcases fourPairs_fourEdgeOrder p e with hp | hp
  · rw [hp]
  · rw [hp]
    change (u (p (fourPairs e).2) - u (p (fourPairs e).1)) *
      (v (p (fourPairs e).2) - v (p (fourPairs e).1)) = _
    ring

/-- In the isolated nontrue triangle pattern the inner signed lengths
    vanish, all three outer lengths are nonzero, and one circular column
    separates every pair of inner bodies. -/
theorem isolated_nontrue_triangle_reindexed_data {F : Type*} [Field F] [DecidableEq F]
    (p : Equiv.Perm (Fin 4)) (u v : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (u (fourPairs e).1 - u (fourPairs e).2) * (v (fourPairs e).1 - v (fourPairs e).2))
    (hU : EdgeMask.ofCoordinates (u (p 0)) (u (p 1)) (u (p 2)) (u (p 3)) =
      ⟨false, false, false, true, true, true⟩)
    (hV : EdgeMask.ofCoordinates (v (p 0)) (v (p 1)) (v (p 2)) (v (p 3)) =
      ⟨false, false, false, false, false, false⟩) :
    (∀ a : Fin 3, r (fourEdgeOrder p (![3, 5, 4] a)) = 0) ∧
    (∀ a : Fin 3, r (fourEdgeOrder p (![0, 1, 2] a)) ≠ 0) ∧
    Function.Injective (fun a : Fin 3 => v (p a.succ)) := by
  have u12 : u (p 1) = u (p 2) := of_decide_eq_true (congrArg EdgeMask.e23 hU)
  have u13 : u (p 1) = u (p 3) := of_decide_eq_true (congrArg EdgeMask.e24 hU)
  have u23 : u (p 2) = u (p 3) := of_decide_eq_true (congrArg EdgeMask.e34 hU)
  have u01 : u (p 0) ≠ u (p 1) := of_decide_eq_false (congrArg EdgeMask.e12 hU)
  have u02 : u (p 0) ≠ u (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hU)
  have u03 : u (p 0) ≠ u (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hU)
  have v01 : v (p 0) ≠ v (p 1) := of_decide_eq_false (congrArg EdgeMask.e12 hV)
  have v02 : v (p 0) ≠ v (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hV)
  have v03 : v (p 0) ≠ v (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hV)
  have v12 : v (p 1) ≠ v (p 2) := of_decide_eq_false (congrArg EdgeMask.e23 hV)
  have v13 : v (p 1) ≠ v (p 3) := of_decide_eq_false (congrArg EdgeMask.e24 hV)
  have v23 : v (p 2) ≠ v (p 3) := of_decide_eq_false (congrArg EdgeMask.e34 hV)
  have h (e : Fin 6) := circular_length_equations_reindexed p u v r hSq e
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 3).trans (by change (u (p 1) - u (p 2)) * _ = 0; rw [u12, sub_self, zero_mul])
    · exact (h 5).trans (by change (u (p 2) - u (p 3)) * _ = 0; rw [u23, sub_self, zero_mul])
    · exact (h 4).trans (by change (u (p 1) - u (p 3)) * _ = 0; rw [u13, sub_self, zero_mul])
  · intro a
    apply (pow_ne_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 0).symm ▸ mul_ne_zero (sub_ne_zero.mpr u01) (sub_ne_zero.mpr v01)
    · exact (h 1).symm ▸ mul_ne_zero (sub_ne_zero.mpr u02) (sub_ne_zero.mpr v02)
    · exact (h 2).symm ▸ mul_ne_zero (sub_ne_zero.mpr u03) (sub_ne_zero.mpr v03)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact (v12 hab).elim
      | exact (v13 hab).elim
      | exact (v23 hab).elim
      | exact (v12 hab.symm).elim
      | exact (v13 hab.symm).elim
      | exact (v23 hab.symm).elim

end SaariVerification
