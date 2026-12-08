import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

open scoped BigOperators LaurentSeries

private theorem triangle_third_label : ∀ i j : Fin 3, i ≠ j →
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ (∀ e, e = i ∨ e = j ∨ e = k) := by decide

private theorem triangle_other_lead_nonzero {K : Type*} [Field K] (β : Fin 3 → K)
    (hSum : ∑ i, β i = 0) (hAny : ∃ i, β i ≠ 0) {i j : Fin 3} (hi : β i = 0) (hij : i ≠ j) : β j ≠ 0 := by
  classical
  intro hj
  obtain ⟨k, hki, hkj, hAll⟩ := triangle_third_label i j hij
  have hUniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    ext e
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true] using hAll e
  rw [← hUniv, Finset.sum_insert (by simp [hij, hki.symm]),
    Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton, hi, hj, zero_add, zero_add] at hSum
  obtain ⟨e, he⟩ := hAny
  rcases hAll e with rfl | rfl | rfl
  · exact he hi
  · exact he hj
  · exact he hSum

set_option maxHeartbeats 4700000 in
/-- At a star with distinct leading large coordinates, cancellation of the
leading reciprocals puts all three inner signed lengths at the same order. -/
theorem infinity_star_laurent_inner_common_order {K : Type*} [Field K]
    (X Y W : Fin 3 → K⸨X⸩) (p s : ℤ) (x β : Fin 3 → K)
    (hX : ∀ i, LaurentTermAt (X i) p (x i)) (hx : ∀ i, x i ≠ 0)
    (hW : ∀ i, LaurentTermAt (W i) (-s) (β i)) (hNZ : ∀ i, W i ≠ 0)
    (hSq : ∀ i, X i * Y i = ((W i)⁻¹) ^ 2) (hYSum : ∑ i, Y i = 0)
    (hSum : ∑ i, β i = 0) (hAny : ∃ i, β i ≠ 0) :
    (∀ i, β i ≠ 0) ∧ ∀ i, LaurentTermAt (Y i) (2 * s - p) ((β i)⁻¹ ^ 2 * (x i)⁻¹) := by
  classical
  have hSmall (i : Fin 3) (hi : β i ≠ 0) : LaurentTermAt (Y i) (2 * s - p) ((β i)⁻¹ ^ 2 * (x i)⁻¹) := by
    have h := ((hW i).inv hi).sq.mul ((hX i).inv (hx i))
    have he : Y i = ((W i)⁻¹) ^ 2 * (X i)⁻¹ := by
      rw [← hSq, mul_right_comm, mul_inv_cancel₀ ((hX i).ne_zero (hx i)), one_mul]
    rw [← he, neg_neg, ← sub_eq_add_neg] at h
    exact h
  have hβ (i : Fin 3) : β i ≠ 0 := by
    intro hi
    have hRest (j : Fin 3) (hj : j ∈ Finset.univ.erase i) :
        LaurentTermAt (Y j) (2 * s - p) ((β j)⁻¹ ^ 2 * (x j)⁻¹) :=
      hSmall j (triangle_other_lead_nonzero β hSum hAny hi (Finset.mem_erase.mp hj).1.symm)
    have hTail := LaurentTermAt.finset_sum (Finset.univ.erase i) hRest
    have hY : Y i = -(∑ j ∈ Finset.univ.erase i, Y j) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hYSum
      exact eq_neg_of_add_eq_zero_right hYSum
    have hTerm : LaurentTermAt (Y i) (2 * s - p) _ := hY.symm ▸ hTail.neg
    have hProd := (hX i).mul hTerm
    rw [hSq, show p + (2 * s - p) = 2 * s by omega] at hProd
    have hOne := hProd.mul (hW i).sq
    rw [show 2 * s + 2 * -s = 0 by omega, hi, zero_pow (by decide : 2 ≠ 0), mul_zero,
      ← mul_pow, inv_mul_cancel₀ (hNZ i), one_pow] at hOne
    exact one_ne_zero (by simpa only [← HahnSeries.single_zero_one, HahnSeries.coeff_single_same] using hOne.coeff)
  exact ⟨hβ, fun i => hSmall i (hβ i)⟩

end SaariVerification
