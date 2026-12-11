import SaariVerification.ReducedFrameBoundary

/-!
Unit lifts of the four exterior signed lengths give regular exterior
reciprocal coordinates in the reduced field.
-/
namespace SaariVerification.NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) {i j : Fin 4}

private theorem reduced_reciprocal_diagonal (a : Fin 4) :
    q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, a)) = 0 := by
  unfold reducedFieldCoordinate reducedPhasePolynomialValue
  have h : Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (MvPolynomial.X (.inr (a, a))) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply mem_polynomialFlowIdeal.mpr
    intro t _
    simp only [MvPolynomial.aeval_X, reducedPhaseValue, phaseValue, newtonDistance_self,
      inv_zero, Complex.ofReal_zero]
  rw [h, map_zero]

/-- The self-pair has zero reciprocal coordinate in the reduced field. -/
theorem reducedField_reciprocal_diagonal (a : Fin 4) :
    q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, a)) = 0 :=
  q.reduced_reciprocal_diagonal a

variable [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime] [(q.reducedPhaseIdeal i j).IsPrime]

/-- Regular lifts with unit exterior lengths give regular reciprocal
    coordinates away from the two adjacent edges `01` and `02`. -/
theorem reduced_reciprocals_regular_except_adjacent (hij : i ≠ j)
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] q.ReducedPhaseFunctionField i j) (r : Fin 6 → A)
    (hLength : ∀ e, f (r e) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e))
    (hUnits : ∀ e, e ≠ (0 : Fin 6) → e ≠ 1 → IsUnit (r e))
    (a b : Fin 4) (hExterior : (a, b) ∉ ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 4 × Fin 4))) :
    q.reducedFieldCoordinate (i := i) (j := j) (.inr (a, b)) ∈ f.toRingHom.range := by
  let p := q.reducedFieldCoordinate (i := i) (j := j)
  let excluded : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 0), (2, 0)}
  have hSwap (a b : Fin 4) : (b, a) ∈ excluded ↔ (a, b) ∈ excluded := by decide +revert
  have hPairs : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hReg (e : Fin 6) (h : fourPairs e ∉ excluded) : p (.inr (fourPairs e)) ∈ f.toRingHom.range := by
    have h₀ : e ≠ 0 := fun h' => h (h' ▸ (by decide : fourPairs 0 ∈ excluded))
    have h₁ : e ≠ 1 := fun h' => h (h' ▸ (by decide : fourPairs 1 ∈ excluded))
    obtain ⟨u, hu⟩ := hUnits e h₀ h₁
    have he := q.signedDistance_eq_inverse_reducedReciprocal hij (hPairs e)
    change q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength e) = (p (.inr (fourPairs e)))⁻¹ at he
    have hInv : p (.inr (fourPairs e)) = (f (r e))⁻¹ := by rw [hLength, he, inv_inv]
    refine ⟨↑(u⁻¹ : Aˣ), ?_⟩
    change f (↑(u⁻¹ : Aˣ)) = p (.inr (fourPairs e))
    rw [hInv, ← hu]
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul f, Units.mul_inv, map_one]
  rcases fourPairs_exhaustive a b with h | ⟨e, h | h⟩
  · subst b
    rw [q.reduced_reciprocal_diagonal]
    exact f.toRingHom.range.zero_mem
  · rw [← h]
    exact hReg e (h ▸ hExterior)
  · have hn : b ≠ a := by
      have he := hPairs e
      rwa [h] at he
    rw [q.reducedReciprocal_comm hij hn.symm, ← h]
    exact hReg e (fun he => hExterior ((hSwap a b).mp (h ▸ he)))

end SaariVerification.NewtonianTrajectory
