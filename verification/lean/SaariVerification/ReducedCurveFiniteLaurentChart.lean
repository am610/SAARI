import SaariVerification.ReducedCurveFiniteAdjacent
import SaariVerification.ReducedFiniteTransverseSignedChart

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 285000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15100000 in
/-- A finite normalized place of the distance curve admits an inertial
Laurent chart. Any pole of a reciprocal length gives a zero constant
coefficient for the corresponding edge. -/
theorem reducedField_normalized_curve_finite_inertial_chart
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (hDim : ((Algebra.trdeg ℂ K).toNat : WithBot ℕ∞) = 1)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hp₀ : p ≠ ⊥)
    (hFinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0) :
    ∃ (F : Type) (hField : Field F),
    letI : Field F := hField
    ∃ (_hChar : CharZero F) (hAlg : Algebra ℂ F),
    letI : Algebra ℂ F := hAlg
    let t : F⸨X⸩ := HahnSeries.single 1 1
    ∃ (N : ℕ) (c : F⟦X⟧ˣ)
      (S : FiniteLaurentNewtonianSystem ℂ F
        (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩)) (0 : Derivation ℂ F F))
        (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
      0 < N ∧ ∀ edge, (algebraMap K L (coords (some edge)))⁻¹ ∉ Set.range f →
        PowerSeries.constantCoeff F (S.edge edge) = 0 := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hfC
  have hf : Function.Injective f := IsFractionRing.injective A L
  obtain ⟨r, hLength⟩ := normalized_finite_chart_affine_lifts coords hOne hChart p f hfC hFinite
  have hD₀ : D ≠ 0 := by
    intro hz
    apply q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    ext x
    apply e.injective
    rw [← hD, hz, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  obtain ⟨z, m, u, hz, hReg, hTrans⟩ := normalized_curve_place_primitive_transverse coords hOne
    hGen hDim hChart p hp₀ f hfC D hD₀
  let b := e.toAlgHom.comp (q.signedDistanceFieldToReducedPhaseFunctionField hij)
  obtain ⟨edge, unit, hunit⟩ := q.finite_boundary_exists_unit_signedLength b fA hf hcenter ht₀ hI
    (fun a => ⟨r a, (hLength a).trans (hCoords a)⟩)
  let k := (fourPairs edge).1
  let l := (fourPairs edge).2
  have hPairs : ∀ a : Fin 6, (fourPairs a).1 ≠ (fourPairs a).2 := by decide
  have hkl : k ≠ l := hPairs edge
  letI : (q.reducedPhaseIdeal k l).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hkl
  let L₀ := q.ReducedPhaseFunctionField k l
  let E := (q.reducedPhaseFunctionFieldFrameEquiv hij hkl).trans e
  let g : A →ₐ[ℂ] L₀ := E.symm.toAlgHom.comp fA
  have hg (a : A) : E (g a) = f a := E.apply_symm_apply _
  have hgInj : Function.Injective g := E.symm.injective.comp hf
  letI : Algebra A L₀ := g.toRingHom.toAlgebra
  letI : @IsScalarTower ℂ A L₀ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom g
  letI : FaithfulSMul A L₀ := (faithfulSMul_iff_algebraMap_injective A L₀).mpr hgInj
  letI : IsFractionRing A L₀ := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a, b', _, h⟩ := IsFractionRing.div_surjective (A := A) (E x)
    refine ⟨a, b', E.injective ?_⟩
    change E x = E (g a / g b')
    rw [map_div₀ E, hg, hg]
    exact h.symm
  have hLengthE (a : Fin 6) : f (r a) = E (q.signedDistanceFieldToReducedPhaseFunctionField hkl
      (q.signedLength a)) := by
    rw [hLength, hCoords]
    change _ = e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength a)))
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl]
  have hr (a : Fin 6) : g (r a) = q.signedDistanceFieldToReducedPhaseFunctionField hkl
      (q.signedLength a) := E.injective ((hg _).trans (hLengthE a))
  have hUnitE : fA (unit : A) = E (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength edge)) := by
    change f (unit : A) = _
    exact hunit.trans ((hCoords edge).symm.trans ((hLength edge).symm.trans (hLengthE edge)))
  have hRef : (q.signedDistanceFieldToReducedPhaseFunctionField hkl
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (k, l))))⁻¹ ∈ Set.range (fun a : A => g a) := by
    refine ⟨↑unit⁻¹, ?_⟩
    change g (↑unit⁻¹ : A) = (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength edge))⁻¹
    apply E.injective
    rw [hg, map_inv₀ E, map_units_inv]
    exact congrArg Inv.inv hUnitE
  let D₀ := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl
  have hDE (a : L₀) : D (E a) = E (D₀ a) := by
    change D (e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl a)) =
      e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl (D₀ a))
    rw [hD, q.reducedPhaseFieldDerivation_changeFrame ho hc ⟨t₀, ht₀⟩ hij hkl]
  have hScaled (a : A) : E (g z ^ m * D₀ (g a)) = f z ^ m * D (f a) := by
    rw [map_mul E, map_zpow₀ E, hg, ← hDE, hg]
  have hReg' (a : A) : g z ^ m * D₀ (g a) ∈ Set.range (fun v : A => g v) := by
    obtain ⟨v, hv⟩ := hReg a
    exact ⟨v, E.injective ((hg v).trans (hv.trans (hScaled a).symm))⟩
  have hTrans' : g z ^ m * D₀ (g z) = g (u : A) := by
    apply E.injective
    rw [hScaled, hg, hTrans]
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain : IsDomain A := IsLocalization.isDomain_of_local_atPrime hp
  obtain ⟨c, S, hR⟩ :=
    @NewtonianTrajectory.reducedField_finite_transverse_signed_chart times q _ _ k l _ hkl ho hc t₀
      ht₀ hcenter hI hn A hA hDomain hDvr kA g.toRingHom.toAlgebra
      (inferInstanceAs (IsFractionRing A L₀)) inferInstance z hz m u r hr hRef hReg' hTrans'
  let F := IsLocalRing.ResidueField (Localization.AtPrime (polynomialResidueIdeal A))
  letI : CharZero F := Algebra.charZero_of_charZero ℂ F
  refine ⟨F, inferInstance, inferInstance, inferInstance, m.toNat + 1, c, S, Nat.succ_pos _, ?_⟩
  intro a ha
  have hZero := signedLength_residue_zero_of_reciprocal_pole f (r a) ((hLength a).symm ▸ ha)
  rw [hR a, hZero, map_zero]

end

end SaariVerification.NewtonianTrajectory
