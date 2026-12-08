import SaariVerification.ReducedNormalizedInfinityStar

namespace SaariVerification

namespace NewtonianTrajectory

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6000000 in
/-- A nonrigid centered constant-inertia trajectory can only have
one-dimensional or three-dimensional squared-distance closure. -/
theorem nonrigid_distance_ring_krullDim_one_or_three
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) :
    ringKrullDim q.DistanceCoordinateRing = 1 ∨ ringKrullDim q.DistanceCoordinateRing = 3 := by
  obtain ⟨hLo, hHi⟩ := q.nonrigid_distance_ring_krullDim_range ho hc hcenter ht₀ hI hn
  let d := ringKrullDim q.DistanceCoordinateRing
  change 0 < d at hLo
  change d ≤ 3 at hHi
  change d = 1 ∨ d = 3
  by_cases hd : d = 1
  · exact Or.inl hd
  have h₁ : 1 ≤ d := by simpa using (WithBot.add_one_le_iff (n := 0)).mpr hLo
  have h₂ : 2 ≤ d := by
    simpa using (WithBot.add_one_le_iff (n := 1)).mpr (lt_of_le_of_ne h₁ (Ne.symm hd))
  letI : q.phaseIdeal.IsPrime := q.phaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc ⟨t₀, ht₀⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  letI : (q.reducedPhaseIdeal 0 1).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ h01
  have hTwo : d ≠ 2 := q.reducedField_distance_dimension_two_false h01 ho hc hcenter ht₀ hI hn
  have h₃ : 3 ≤ d := by
    simpa using (WithBot.add_one_le_iff (n := 2)).mpr (lt_of_le_of_ne h₂ hTwo.symm)
  exact Or.inr (le_antisymm hHi h₃)

end NewtonianTrajectory

/-- Excluding nonrigid trajectories in dimensions one and three
completes the equal-mass planar Saari theorem. -/
theorem planarFourBodySaari_of_dimension_one_three
    (hOne : ∀ {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times),
      IsOpen times → IsPreconnected times → q.IsCentered →
      ∀ {t₀ : ℝ}, t₀ ∈ times → (∀ t ∈ times, q.moment t = q.moment t₀) →
      ringKrullDim q.DistanceCoordinateRing = 1 → q.IsRigidRotation)
    (hThree : ∀ {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times),
      IsOpen times → IsPreconnected times → q.IsCentered →
      ∀ {t₀ : ℝ}, t₀ ∈ times → (∀ t ∈ times, q.moment t = q.moment t₀) →
      ringKrullDim q.DistanceCoordinateRing = 3 → q.IsRigidRotation) : PlanarFourBodySaari := by
  classical
  intro times q ho hc hcenter hI
  obtain ⟨I, hI⟩ := hI
  by_cases ht : times.Nonempty
  · obtain ⟨t₀, ht₀⟩ := ht
    have hFixed (t : ℝ) (h : t ∈ times) : q.moment t = q.moment t₀ :=
      (hI t h).trans (hI t₀ ht₀).symm
    by_contra hn
    rcases q.nonrigid_distance_ring_krullDim_one_or_three ho hc hcenter ht₀ hFixed hn with hd | hd
    · exact hn (hOne q ho hc hcenter ht₀ hFixed hd)
    · exact hn (hThree q ho hc hcenter ht₀ hFixed hd)
  · exact ⟨0, fun t ht' => (ht ⟨t, ht'⟩).elim⟩

end SaariVerification
