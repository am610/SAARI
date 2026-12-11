import SaariVerification.InfinityPairedStarTime
import SaariVerification.InfinityStarCircularColumns

namespace SaariVerification

open scoped LaurentSeries BigOperators

namespace LaurentCircularNewtonianSystem

variable {K : Type*} [Field K] [CharZero K] {D : K⸨X⸩ → K⸨X⸩} {I J U : K}

/-- Once the outer body is labeled zero, the two maximal outer edges
fix the leading orientation up to exchanging the circular columns. -/
theorem paired_star_leading_orientation
    (S : LaurentCircularNewtonianSystem K D I J U)
    (p : ℤ) (hp : p < 0) (x y : Fin 4 → K) (r : Fin 6 → K)
    (hX : ∀ a, LaurentTermAt (S.x a) p (x a)) (hY : ∀ a, LaurentTermAt (S.y a) p (y a))
    (hR : ∀ e, LaurentTermAt (S.edge e) p (r e))
    (hPole : ∀ e, (S.edge e).order < 0 ↔ e.val < 3)
    (hMax : ∀ e, e.val < 2 → r e ≠ 0) :
    (∃ w : K, w ≠ 0 ∧ x 0 = 0 ∧ y 0 = -3 * w ∧ (∀ a : Fin 3, y a.succ = w) ∧ x 1 ≠ 0) ∨
    (∃ w : K, w ≠ 0 ∧ y 0 = 0 ∧ x 0 = -3 * w ∧ (∀ a : Fin 3, x a.succ = w) ∧ y 1 ≠ 0) := by
  obtain ⟨hCX, hCY, hI, hSq⟩ := S.leading_shape_equations p hp x y r hX hY hR
  have hZero (e : Fin 6) (he : ¬ e.val < 3) :
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2) = 0 := by
    have hz : r e = 0 := by
      by_contra hn
      exact he ((hPole e).mp (((hR e).order_eq hn).trans_lt hp))
    rw [hSq, hz, zero_pow (by decide : 2 ≠ 0)]
  have hN (e : Fin 6) (he : r e ≠ 0) :
      (x (fourPairs e).1 - x (fourPairs e).2) * (y (fourPairs e).1 - y (fourPairs e).2) ≠ 0 :=
    (hSq e).trans_ne (pow_ne_zero 2 he)
  have h₀ := hN 0 (hMax 0 (by decide))
  by_cases h₂ : r 2 = 0
  · have hZ : (x 0 - x 3) * (y 0 - y 3) = 0 := by
      have h := hSq 2
      simpa only [h₂, zero_pow (by decide : 2 ≠ 0)] using h
    rcases infinity_adjacent_two_poles_leading_shape x y hCX hCY hI h₀ hZ
      (hZero 3 (by decide)) (hZero 4 (by decide)) (hZero 5 (by decide)) with
      ⟨v, w, hv, hw, hX', hY'⟩ | ⟨v, w, hv, hw, hY', hX'⟩
    · left
      refine ⟨w, hw, ?_, ?_, fun a => ?_, ?_⟩
      · rw [hX']; rfl
      · rw [hY']; rfl
      · rw [hY']; fin_cases a <;> rfl
      · rwa [hX']
    · right
      refine ⟨w, hw, ?_, ?_, fun a => ?_, ?_⟩
      · rw [hY']; rfl
      · rw [hX']; rfl
      · rw [hX']; fin_cases a <;> rfl
      · rwa [hY']
  · have hOutside (i : Fin 3) :
        (x 0 - x i.succ) * (y 0 - y i.succ) ≠ 0 := by
      fin_cases i
      · exact h₀
      · exact hN 1 (hMax 1 (by decide))
      · exact hN 2 h₂
    have hInner (i j : Fin 3) :
        (x i.succ - x j.succ) * (y i.succ - y j.succ) = 0 := by
      have h (a b : Fin 4) : (x a - x b) * (y a - y b) = (x b - x a) * (y b - y a) := by ring
      fin_cases i <;> fin_cases j
      all_goals first | exact mul_eq_zero.mpr (Or.inl (sub_self _)) |
        exact hZero 3 (by decide) | exact hZero 4 (by decide) | exact hZero 5 (by decide) |
        rw [h]; first | exact hZero 3 (by decide) | exact hZero 4 (by decide) | exact hZero 5 (by decide)
    rcases infinity_star_leading_circular_columns x y hCX hCY hI hOutside hInner with
      ⟨w, hw, hx, hy, hl⟩ | ⟨w, hw, hy, hx, hl⟩
    · exact Or.inl ⟨w, hw, hx, hy, fun a => (hl a).1, (hl 0).2⟩
    · exact Or.inr ⟨w, hw, hy, hx, fun a => (hl a).1, (hl 0).2⟩

/-- Relabeling the bodies transports the complementary reciprocal
identities by the induced edge permutation. -/
theorem pair_potentials_relabel
    (S : LaurentCircularNewtonianSystem K D I J U) (σ : Equiv.Perm (Fin 4))
    (C : Fin 6 → K) (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev = HahnSeries.C (C e))
    (e : Fin 6) :
    (S.relabel σ).reciprocal e + (S.relabel σ).reciprocal e.rev =
      HahnSeries.C (C (fourEdgeOrder σ e)) := by
  simpa only [LaurentCircularNewtonianSystem.reciprocal_eq_inv_edge, S.edge_relabel, fourEdgeOrder_rev]
    using hPair (fourEdgeOrder σ e)

/-- A star of poles has zero exterior reciprocal residues and the
complementary constants as its three inner reciprocal residues. -/
theorem polar_star_reciprocal_residues
    (S : LaurentCircularNewtonianSystem K D I J U)
    (C : Fin 6 → K) (hPair : ∀ e, S.reciprocal e + S.reciprocal e.rev = HahnSeries.C (C e))
    (hPole : ∀ e, (S.edge e).order < 0 ↔ e.val < 3) :
    (∀ a, (S.w 0 a).coeff 0 = 0) ∧
      (S.w 1 2).coeff 0 = C 2 ∧ (S.w 2 3).coeff 0 = C 0 ∧ (S.w 1 3).coeff 0 = C 1 := by
  have hPolar (e : Fin 6) (he : e.val < 3) : (S.reciprocal e).coeff 0 = 0 := by
    rw [S.reciprocal_eq_inv_edge]
    have hh := (LaurentTermAt.of_series (S.edge e)).inv
      (HahnSeries.leadingCoeff_ne_iff.mpr (S.edge_nonzero e))
    exact (hh.earlier (neg_pos.mpr ((hPole e).mpr he))).coeff
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · fin_cases a
    · change (S.w 0 0).coeff 0 = 0
      rw [S.diagonal, HahnSeries.coeff_zero]
    · exact hPolar 0 (by decide)
    · exact hPolar 1 (by decide)
    · exact hPolar 2 (by decide)
  · exact S.complementary_reciprocal_coefficient_of_pole 2 (C 2) (hPair 2) ((hPole 2).mpr (by decide))
  · exact S.complementary_reciprocal_coefficient_of_pole 0 (C 0) (hPair 0) ((hPole 0).mpr (by decide))
  · exact S.complementary_reciprocal_coefficient_of_pole 1 (C 1) (hPair 1) ((hPole 1).mpr (by decide))

end LaurentCircularNewtonianSystem

end SaariVerification
