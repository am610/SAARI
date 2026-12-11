import SaariVerification.ReducedAdjacentProjectiveSigned
import SaariVerification.ReducedPhaseRelabel

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 11000000 in
/-- The finite adjacent exclusion applies in any labeling of the
bodies, with the same physical-time derivation. -/
theorem reducedField_finite_adjacent_reindexed_of_fraction_field_equiv
    {A L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (f : A →ₐ[ℂ] L) (hf : Function.Injective f)
    (hFrac : letI : Algebra A L := f.toRingHom.toAlgebra; IsFractionRing A L)
    (z : A) (hz : Irreducible z) (m : ℤ)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ Set.range f)
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (order : Equiv.Perm (Fin 4))
    (hZero : r (fourEdgeOrder order 0) ∈ IsLocalRing.maximalIdeal A)
    (hUnits : ∀ a, a ≠ fourEdgeOrder order 0 → a ≠ fourEdgeOrder order 1 → IsUnit (r a))
    (hBehavior : (∃ c : A, f z ^ m * D (f z) = f (z * c) ∧
      ∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ m * D (f (r a))) ∨
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) : False := by
  let q' := q.relabel order
  let i' := order.symm i
  let j' := order.symm j
  have hij' : i' ≠ j' := order.symm.injective.ne hij
  have hi : order i' = i := order.apply_symm_apply i
  have hj : order j' = j := order.apply_symm_apply j
  have hFrame : order i' ≠ order j' := order.injective.ne hij'
  let ht : times.Nonempty := ⟨t₀, ht₀⟩
  letI : q'.phaseIdeal.IsPrime := q'.phaseIdeal_isPrime ho hc ht
  letI : q'.signedDistanceIdeal.IsPrime := q'.signedDistanceIdeal_isPrime ho hc ht
  letI : (q'.reducedPhaseIdeal i' j').IsPrime := q'.reducedPhaseIdeal_isPrime ho hc ht hij'
  letI : (q.reducedPhaseIdeal (order i') (order j')).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ht hFrame
  let φ := q.reducedPhaseFunctionFieldRelabelEquiv order (a := i') (b := j')
  let ψ := q.reducedPhaseFunctionFieldFrameEquiv hij hFrame
  let e' : q'.ReducedPhaseFunctionField i' j' ≃ₐ[ℂ] L := (φ.trans ψ).trans e
  have hD' (x : q'.ReducedPhaseFunctionField i' j') :
      D (e' x) = e' (q'.reducedPhaseFieldDerivation ho hc ht hij' x) := by
    change D (e (ψ (φ x))) = e (ψ (φ (q'.reducedPhaseFieldDerivation ho hc ht hij' x)))
    rw [hD, q.reducedPhaseFieldDerivation_changeFrame ho hc ht hij hFrame,
      q.reducedPhaseFieldDerivation_relabel order ho hc ht hij']
  have hSigned (a b : Fin 4) (hab : a ≠ b) :
      e' (q'.signedDistanceFieldToReducedPhaseFunctionField hij'
        (algebraMap _ q'.SignedDistanceField (q'.signedCoordinate (a, b)))) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij
        (algebraMap _ q.SignedDistanceField (q.signedCoordinate (order a, order b)))) := by
    change e (ψ (φ (q'.signedDistanceFieldToReducedPhaseFunctionField hij'
      (algebraMap _ q'.SignedDistanceField (q'.signedCoordinate (a, b)))))) = _
    rw [q.reducedSignedCoordinate_relabel order hij' hab,
      q.reducedPhaseFrameEquiv_signedDistances hij hFrame]
  have hRef' : (e' (q'.signedDistanceFieldToReducedPhaseFunctionField hij'
      (algebraMap _ q'.SignedDistanceField (q'.signedCoordinate (i', j')))))⁻¹ ∈ Set.range f := by
    rwa [hSigned i' j' hij', hi, hj]
  let r' := r ∘ fourEdgeOrder order
  have hLength' (a : Fin 6) :
      f (r' a) = e' (q'.signedDistanceFieldToReducedPhaseFunctionField hij' (q'.signedLength a)) := by
    have hPair : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
    change f (r (fourEdgeOrder order a)) = e' (q'.signedDistanceFieldToReducedPhaseFunctionField hij'
      (algebraMap _ q'.SignedDistanceField (q'.signedCoordinate ((fourPairs a).1, (fourPairs a).2))))
    rw [hLength, q.signedLength_fourEdgeOrder order a, hSigned _ _ (hPair a)]
  have hUnits' (a : Fin 6) (ha : a ≠ 0) (hb : a ≠ 1) : IsUnit (r' a) :=
    hUnits _ ((fourEdgeOrder order).injective.ne ha) ((fourEdgeOrder order).injective.ne hb)
  have hBehavior' : (∃ c : A, f z ^ m * D (f z) = f (z * c) ∧
      ∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ m * D (f (r' a))) ∨
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) := by
    rcases hBehavior with ⟨c, hc, a, s, hs, hvar⟩ | h
    · refine Or.inl ⟨c, hc, (fourEdgeOrder order).symm a, s, hs, ?_⟩
      simpa only [r', Function.comp_apply, Equiv.apply_symm_apply] using hvar
    · exact Or.inr h
  apply q'.reducedField_finite_adjacent_of_fraction_field_equiv hij' e' ho hc ht₀
    (q.relabel_centered order hcenter) _ (fun he => hn ((q.relabel_rigid_iff order).mp he))
    D hD' f hf hFrac z hz m hRegular hRef' r' hLength' hZero hUnits' hBehavior'
  intro t ht'
  simpa only [q', q.relabel_moment] using hI t ht'

end

end SaariVerification.NewtonianTrajectory
