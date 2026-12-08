import SaariVerification.ScaledReferenceFrameRegularity

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- The reference bodies have the same transverse coordinate in their
reduced frame. -/
theorem reducedField_reference_transverse_eq {i j : ι} (hij : i ≠ j) :
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    v (.inl (1, i)) = v (.inl (1, j)) := by
  let L := q.ReducedPhaseFunctionField i j
  let Q := q.ReducedPhaseCoordinateRing i j
  let P (a : ι) : PhasePolynomial (PhaseIndex ι) := MvPolynomial.X (.inl (1, a))
  let J := Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j)
  change algebraMap Q L (J (P i)) = algebraMap Q L (J (P j))
  apply congrArg (algebraMap Q L)
  apply Ideal.Quotient.eq.mpr
  apply mem_polynomialFlowIdeal.mpr
  intro t ht
  rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
  simp only [map_sub, P, MvPolynomial.aeval_X, sub_eq_zero]
  have h : (q.rotatedAt ht hij).y t i = (q.rotatedAt ht hij).y t j := by
    simp only [rotatedAt, rotate, frameCosAt, frameSinAt]
    ring
  change ((q.rotatedAt ht hij).y t i : ℂ) = ((q.rotatedAt ht hij).y t j : ℂ)
  exact_mod_cast h

set_option synthInstance.maxHeartbeats 250000 in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 5500000 in
/-- At an infinite boundary, a maximal-pole reference edge makes the
scaled reduced coordinates regular whenever all scaled lengths are regular. -/
theorem reducedField_scaled_positions_regular
    [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime] {i j : ι}
    [(q.reducedPhaseIdeal i j).IsPrime] (hij : i ≠ j) (hcenter : q.IsCentered)
    {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)]
    (s : q.ReducedPhaseFunctionField i j) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let ℓ (a d : ι) := b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, d)))
    (∀ a d, s * ℓ a d ∈ f.range) →
    (∃ u : Aˣ, f (u : A) = s * ℓ i j) →
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    ∀ a, s * v (.inl (0, a)) ∈ f.range ∧ s * v (.inl (1, a)) ∈ f.range := by
  intro L f b ℓ hLength hUnit v
  letI : Nonempty ι := ⟨i⟩
  let x (a : ι) : L := s * v (.inl (0, a))
  let y (a : ι) : L := s * v (.inl (1, a))
  obtain ⟨u, hu⟩ := hUnit
  obtain ⟨hx, hy⟩ := q.reducedField_centered hij hcenter
  have hx' : ∑ a, x a = 0 := by
    change ∑ a, s * v (.inl (0, a)) = 0
    rw [← Finset.mul_sum, hx, mul_zero]
  have hy' : ∑ a, y a = 0 := by
    change ∑ a, s * v (.inl (1, a)) = 0
    rw [← Finset.mul_sum, hy, mul_zero]
  have hY : y i = y j := congrArg (s * ·) (q.reducedField_reference_transverse_eq hij)
  have hSq (a d : ι) : (x a - x d) ^ 2 + (y a - y d) ^ 2 = (s * ℓ a d) ^ 2 := by
    calc
      _ = s ^ 2 * ((v (.inl (0, a)) - v (.inl (0, d))) ^ 2 +
          (v (.inl (1, a)) - v (.inl (1, d))) ^ 2) := by
            dsimp only [x, y]
            ring
      _ = _ := by rw [q.reducedField_signedDistance_sq hij a d, mul_pow]
  have hRef : (x i - x j) ^ 2 = (f (u : A)) ^ 2 := by
    have he := hSq i j
    rw [← hu] at he
    simpa only [hY, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using he
  have hU : f (u : A) ≠ 0 := (u.isUnit.map f).ne_zero
  have hNZ : x i - x j ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hRef
    exact (pow_ne_zero _ hU) hRef.symm
  have hInv : (x i - x j)⁻¹ ∈ f.range := by
    have h := map_units_inv f u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hRef with he | he
    · rw [he, ← h]
      exact ⟨_, rfl⟩
    · rw [he, inv_neg, ← h]
      exact f.range.neg_mem ⟨_, rfl⟩
  exact centered_positions_regular_of_reference_squares (k := ℂ) x y hx' hy' i j hY hNZ hInv
    (fun a d => (hSq a d).symm ▸ f.range.pow_mem (hLength a d) 2)

end

end SaariVerification.NewtonianTrajectory
