import SaariVerification.ReducedAdjacentHorizontal
import SaariVerification.ReducedAdjacentReciprocals

/-!
The finite adjacent exclusion can use regular signed lengths and a
unit reference length as the inputs for all position regularity.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 1900000 in
/-- Regular signed lengths and a unit reference length give regular reduced
    positions and a nonnegative regularizing exponent. -/
theorem reducedField_finite_signed_local_inputs (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] (z : A) (hz : Irreducible z) (m : ℤ) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    ∀ (r : Fin 6 → A), (∀ a, f (r a) = b (q.signedLength a)) →
    (b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) →
    0 ≤ m ∧
    (∀ a, q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) ∈ f.range ∧
      q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) ∈ f.range) := by
  intro L f b D r hLength hRef hRegular
  have hDistances (p : Fin 4 × Fin 4) :
      b (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField (q.signedCoordinate p)) ∈ f.range := by
    rcases p with ⟨a, d⟩
    rcases fourPairs_exhaustive a d with he | ⟨edge, he | he⟩
    · subst d
      simp only [q.signedCoordinate_self, map_zero]
      exact f.range.zero_mem
    · rw [← he]
      exact ⟨r edge, hLength edge⟩
    · rw [q.signedCoordinate_comm, ← he]
      exact ⟨r edge, hLength edge⟩
  have hPositions := q.reduced_positions_regular_of_signedDistances hij hcenter hI A hDistances hRef
  have hzRes : IsLocalRing.residue A z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit z).mp h)
  have hNonneg : 0 ≤ m := q.reduced_finite_signed_boundary_scale_nonneg hij ho hc hcenter ht₀ hI hn
    hDistances hRef (IsLocalRing.residue A) z hz.ne_zero hzRes m hRegular
  exact ⟨hNonneg, hPositions⟩

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 1900000 in
/-- At a finite tangential boundary of a nonrigid trajectory, the finite
    signed lengths supply the position and reciprocal regularity needed to
    exclude a varying adjacent pair of zeros. The scaling may be given as
    an integer power in the original valuation. -/
theorem reducedField_finite_signed_tangent_adjacent_false (hij : i ≠ j)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Algebra A (q.ReducedPhaseFunctionField i j)] [IsFractionRing A (q.ReducedPhaseFunctionField i j)]
    [IsScalarTower ℂ A (q.ReducedPhaseFunctionField i j)] (z : A) (hz : Irreducible z) (m : ℤ) (c : A) :
    let L := q.ReducedPhaseFunctionField i j
    let f := algebraMap A L
    let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    ∀ (r : Fin 6 → A), (∀ a, f (r a) = b (q.signedLength a)) →
    (b (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ f.range →
    (∀ a, f z ^ m * D (f a) ∈ f.range) → f z ^ m * D (f z) = f (z * c) →
    r 0 ∈ IsLocalRing.maximalIdeal A → (∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) →
    (∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ m * D (f (r a))) → False := by
  intro L f b D r hLength hRef hRegular hTangent hZero hUnits hVar
  let g : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hg : Function.Injective g := IsFractionRing.injective A L
  obtain ⟨hNonneg, hPositions⟩ :=
    q.reducedField_finite_signed_local_inputs hij ho hc ht₀ hcenter hI hn z hz m r hLength hRef hRegular
  let n := m.toNat
  have hnCast : (n : ℤ) = m := Int.toNat_of_nonneg hNonneg
  have hRegular' (a : A) : g z ^ n * D (g a) ∈ g.toRingHom.range := by
    change f z ^ n * D (f a) ∈ f.range
    simpa only [← hnCast, zpow_natCast] using hRegular a
  have hTangent' : g z ^ n * D (g z) = g (z * c) := by
    change f z ^ n * D (f z) = f (z * c)
    simpa only [← hnCast, zpow_natCast] using hTangent
  have hVar' : ∃ a, ∃ s : A, IsUnit s ∧ g s = g z ^ n * D (g (r a)) := by
    change ∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ n * D (f (r a))
    simpa only [← hnCast, zpow_natCast] using hVar
  exact q.reducedField_finite_tangential_adjacent_false hij ho hc ht₀ hcenter hI g hg z hz n c
    hPositions hRegular' hTangent' r hLength hZero
    (q.reduced_reciprocals_regular_except_adjacent hij g r hLength hUnits) hVar'

end

end SaariVerification.NewtonianTrajectory
