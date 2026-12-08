import SaariVerification.FiniteBoundaryLabeling

namespace SaariVerification

/-- The finite triangle pattern with one true edge gives the labeled
circular equalities, the three inner zeros, and the three exterior units. -/
theorem true_edge_triangle_reindexed_data {F : Type*} [Field F] [DecidableEq F]
    (p : Equiv.Perm (Fin 4)) (X Y : Fin 4 → F) (r : Fin 6 → F)
    (hSq : ∀ e, r e ^ 2 =
      (X (fourPairs e).1 - X (fourPairs e).2) * (Y (fourPairs e).1 - Y (fourPairs e).2))
    (hX : EdgeMask.ofCoordinates (X (p 0)) (X (p 1)) (X (p 2)) (X (p 3)) =
      ⟨false, false, false, true, false, false⟩)
    (hY : EdgeMask.ofCoordinates (Y (p 0)) (Y (p 1)) (Y (p 2)) (Y (p 3)) =
      ⟨false, false, false, true, true, true⟩) :
    X (p 2) = X (p 1) ∧ Y (p 2) = Y (p 1) ∧ Y (p 3) = Y (p 1) ∧
    X (p 3) ≠ X (p 1) ∧ X (p 3) ≠ X (p 2) ∧
    (∀ a : Fin 3, r (fourEdgeOrder p (![3, 4, 5] a)) = 0) ∧
    (∀ a : Fin 3, r (fourEdgeOrder p (![0, 1, 2] a)) ≠ 0) := by
  have x12 : X (p 1) = X (p 2) := of_decide_eq_true (congrArg EdgeMask.e23 hX)
  have x13 : X (p 1) ≠ X (p 3) := of_decide_eq_false (congrArg EdgeMask.e24 hX)
  have x23 : X (p 2) ≠ X (p 3) := of_decide_eq_false (congrArg EdgeMask.e34 hX)
  have y12 : Y (p 1) = Y (p 2) := of_decide_eq_true (congrArg EdgeMask.e23 hY)
  have y13 : Y (p 1) = Y (p 3) := of_decide_eq_true (congrArg EdgeMask.e24 hY)
  have y23 : Y (p 2) = Y (p 3) := y12.symm.trans y13
  have x01 : X (p 0) ≠ X (p 1) := of_decide_eq_false (congrArg EdgeMask.e12 hX)
  have x02 : X (p 0) ≠ X (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hX)
  have x03 : X (p 0) ≠ X (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hX)
  have y01 : Y (p 0) ≠ Y (p 1) := of_decide_eq_false (congrArg EdgeMask.e12 hY)
  have y02 : Y (p 0) ≠ Y (p 2) := of_decide_eq_false (congrArg EdgeMask.e13 hY)
  have y03 : Y (p 0) ≠ Y (p 3) := of_decide_eq_false (congrArg EdgeMask.e14 hY)
  have h (a : Fin 6) := circular_length_equations_reindexed p X Y r hSq a
  refine ⟨x12.symm, y12.symm, y13.symm, Ne.symm x13, Ne.symm x23, ?_, ?_⟩
  · intro a
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 3).trans (by change _ * (Y (p 1) - Y (p 2)) = 0; rw [y12, sub_self, mul_zero])
    · exact (h 4).trans (by change _ * (Y (p 1) - Y (p 3)) = 0; rw [y13, sub_self, mul_zero])
    · exact (h 5).trans (by change _ * (Y (p 2) - Y (p 3)) = 0; rw [y23, sub_self, mul_zero])
  · intro a
    apply (pow_ne_zero_iff (n := 2) (by decide)).mp
    fin_cases a
    · exact (h 0).symm ▸ mul_ne_zero (sub_ne_zero.mpr x01) (sub_ne_zero.mpr y01)
    · exact (h 1).symm ▸ mul_ne_zero (sub_ne_zero.mpr x02) (sub_ne_zero.mpr y02)
    · exact (h 2).symm ▸ mul_ne_zero (sub_ne_zero.mpr x03) (sub_ne_zero.mpr y03)

/-- If the three signed internal lengths vanish on the divisor, a
varying signed length is one of the three exterior edges. -/
theorem true_edge_triangle_exterior_variation {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (d : Derivation k F F)
    (p : Equiv.Perm (Fin 4)) (r : Fin 6 → F)
    (hInner : ∀ a : Fin 3, r (fourEdgeOrder p (![3, 4, 5] a)) = 0)
    (hVar : ∃ a, d (r a) ≠ 0) :
    ∃ a : Fin 3, d (r (fourEdgeOrder p (![0, 1, 2] a))) ≠ 0 := by
  have hFixed (a : Fin 3) : d (r (fourEdgeOrder p (![3, 4, 5] a))) = 0 := by rw [hInner, map_zero]
  have hFrom (j : Fin 6) (hj : d (r (fourEdgeOrder p j)) ≠ 0) :
      ∃ a : Fin 3, d (r (fourEdgeOrder p (![0, 1, 2] a))) ≠ 0 := by
    fin_cases j
    · exact ⟨0, hj⟩
    · exact ⟨1, hj⟩
    · exact ⟨2, hj⟩
    · exact (hj (hFixed 0)).elim
    · exact (hj (hFixed 1)).elim
    · exact (hj (hFixed 2)).elim
  obtain ⟨i, hi⟩ := hVar
  exact hFrom ((fourEdgeOrder p).symm i) (by simpa only [Equiv.apply_symm_apply] using hi)

end SaariVerification
