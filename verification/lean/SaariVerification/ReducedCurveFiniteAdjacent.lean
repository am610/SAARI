import SaariVerification.ReducedPoleSpecialization
import SaariVerification.NormalizedProjectiveCurvePlace
import SaariVerification.ReducedAdjacentNormalizedRelabel
import SaariVerification.ReducedNormalizedFinitePatterns

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 17000000 in
/-- A finite place on a one-dimensional distance closure cannot have
only two adjacent poles of reciprocal lengths. Its primitive derivation
is transverse because the residue field is algebraic. -/
theorem reducedField_normalized_curve_finite_adjacent_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (a b : Fin 6) (hab : a ≠ b)
    (ha : (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)
    (hOther : ∀ v, v ≠ a → v ≠ b →
      (algebraMap K L (coords (some v)))⁻¹ ∈ Set.range f)
    (hFinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0)
    (hp₀ : p ≠ ⊥) (hDim : ((Algebra.trdeg ℂ K).toNat : WithBot ℕ∞) = 1) : False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let ρ := IsLocalRing.residue A
  obtain ⟨r, hr⟩ := normalized_finite_chart_affine_lifts coords hOne hChart p f hfC hFinite
  have ha₀ : ρ (r a) = 0 := signedLength_residue_zero_of_reciprocal_pole f (r a) ((hr a).symm ▸ ha)
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  have hfK (x : ℂ) : f (algebraMap ℂ A x) = algebraMap ℂ L x := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R x))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L x).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  let g := e.toAlgHom.comp (q.signedDistanceFieldToReducedPhaseFunctionField hij)
  obtain ⟨edge, unit, hunit⟩ := q.finite_boundary_exists_unit_signedLength g fA hf hcenter ht₀ hI
    (fun v => ⟨r v, (hr v).trans (hCoords v)⟩)
  let k := (fourPairs edge).1
  let l := (fourPairs edge).2
  have hPairs : ∀ v : Fin 6, (fourPairs v).1 ≠ (fourPairs v).2 := by decide
  have hkl : k ≠ l := hPairs edge
  letI : (q.reducedPhaseIdeal k l).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hkl
  let E := (q.reducedPhaseFunctionFieldFrameEquiv hij hkl).trans e
  have hE (v : Fin 6) : algebraMap K L (coords (some v)) =
      E (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength v)) := by
    change _ = e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength v)))
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl, ← hCoords]
  have hRef : (E (q.signedDistanceFieldToReducedPhaseFunctionField hkl
      (algebraMap q.SignedDistanceCoordinateRing q.SignedDistanceField
        (q.signedCoordinate (k, l)))))⁻¹ ∈ Set.range f := by
    refine ⟨↑unit⁻¹, ?_⟩
    change f (↑unit⁻¹ : A) = (E (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength edge)))⁻¹
    rw [map_units_inv, ← hE]
    exact congrArg Inv.inv (hunit.trans (hCoords edge).symm)
  have hDE (x : q.ReducedPhaseFunctionField k l) :
      D (E x) = E (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl x) := by
    change D (e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl x)) =
      e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl x))
    rw [hD, q.reducedPhaseFieldDerivation_changeFrame ho hc ⟨t₀, ht₀⟩ hij hkl]
  have hNZ : D ≠ 0 := by
    intro hZero
    apply q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    ext x
    apply e.injective
    rw [← hD, hZero, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  obtain ⟨z, m, u, hz, hRegular, hTime⟩ := normalized_curve_place_primitive_transverse coords hOne hGen
    hDim hChart p hp₀ f hfC D hNZ
  have hUnits (v : Fin 6) (hav : v ≠ a) (hbv : v ≠ b) : IsUnit (r v) := by
    obtain ⟨w, hw⟩ := hOther v hav hbv
    apply isUnit_iff_exists_inv.mpr
    refine ⟨w, hf ?_⟩
    rw [map_mul f, hr v, hw, map_one f, mul_inv_cancel₀]
    intro he
    have h := (hCoords v).symm.trans he
    exact (map_ne_zero_iff e e.injective).mpr
      ((map_ne_zero_iff (q.signedDistanceFieldToReducedPhaseFunctionField hij)
        (q.signedDistanceFieldToReducedPhaseFunctionField hij).injective).mpr
          (q.signedLength_ne_zero ht₀ v)) h
  obtain ⟨σ, hFirst, hSecond⟩ := adjacent_four_edges_reindexed a b hab hAdj
  apply q.reducedField_finite_adjacent_reindexed_of_fraction_field_equiv hkl E ho hc ht₀ hcenter hI hn
    D hDE fA hf hFrac z hz m hRegular hRef r (fun v => (hr v).trans (hE v)) σ
  · rw [hFirst]
    exact (IsLocalRing.residue_eq_zero_iff (r a)).mp ha₀
  · intro v hv hw
    exact hUnits v (hFirst ▸ hv) (hSecond ▸ hw)
  · exact Or.inr ⟨u, hTime⟩

end

end SaariVerification.NewtonianTrajectory
