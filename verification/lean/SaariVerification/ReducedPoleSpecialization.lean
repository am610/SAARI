import SaariVerification.OrbitBoundaryDivisor
import SaariVerification.NormalizedFiniteCoordinates

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.signedDistanceIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 185000 in
set_option maxHeartbeats 3100000 in
/-- The pole of a complementary potential on the normalized chart
forces adjacent reciprocal poles in its local field. -/
theorem normalized_complementary_potential_pole_edges
    {L : Type*} [Field L] [Algebra ℂ L] [Algebra q.SignedDistanceField L]
    [IsScalarTower ℂ q.SignedDistanceField L]
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hU : ∀ t ∈ times, q.potential t = q.potential t₀)
    {chart : Option (Fin 6)}
    (p : Ideal (integralClosure (projectiveChartRing ℂ q.signedProjectiveCoordinates chart) L)) [p.IsPrime]
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ q.signedProjectiveCoordinates chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (s : Fin 3) (hPole : algebraMap q.SignedDistanceField L (q.complementaryPotential s) ∉ Set.range f) :
    ∃ a b : Fin 6, a ≠ b ∧
      (algebraMap q.SignedDistanceField L (q.signedLength a))⁻¹ ∉ Set.range f ∧
      (algebraMap q.SignedDistanceField L (q.signedLength b))⁻¹ ∉ Set.range f ∧
      ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
        (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) := by
  let K := q.SignedDistanceField
  let R := projectiveChartRing ℂ q.signedProjectiveCoordinates chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let hRing : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  let image : Subring L := @RingHom.range A L hRing.toRing _ f
  let B : Subring K := Subring.comap (algebraMap K L) image
  have hConst (u : ℂ) : algebraMap ℂ K u ∈ B := by
    change algebraMap K L (algebraMap ℂ K u) ∈ Set.range f
    let t := algebraMap ℂ R u
    refine ⟨algebraMap C A (algebraMap R C t), ?_⟩
    change f (algebraMap C A (algebraMap R C t)) = algebraMap K L (algebraMap ℂ K u)
    rw [hfC, ← IsScalarTower.algebraMap_apply R C L, IsScalarTower.algebraMap_apply R K L]
    rfl
  obtain ⟨a, b, hab, ha, hb, hAdj⟩ := q.complementaryPotential_pole_has_adjacent_edges ht₀ hU B hConst s hPole
  refine ⟨a, b, hab, ?_, ?_, hAdj⟩
  · change algebraMap K L ((q.signedLength a)⁻¹) ∉ Set.range f at ha
    simpa only [map_inv₀] using ha
  · change algebraMap K L ((q.signedLength b)⁻¹) ∉ Set.range f at hb
    simpa only [map_inv₀] using hb

/-- A reciprocal pole at a finite place marks a zero signed-length
residue in any regular lift. -/
theorem signedLength_residue_zero_of_reciprocal_pole
    {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (f : A →+* L) (r : A) (hPole : (f r)⁻¹ ∉ Set.range f) :
    IsLocalRing.residue A r = 0 := by
  by_contra h
  obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h
  refine hPole ⟨↑u⁻¹, ?_⟩
  rw [← hu, map_units_inv]

end

end SaariVerification.NewtonianTrajectory
