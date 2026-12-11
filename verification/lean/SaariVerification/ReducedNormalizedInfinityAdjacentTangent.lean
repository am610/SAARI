import SaariVerification.NormalizedInfinityReference
import SaariVerification.ReducedInfinityAdjacentTangent
import SaariVerification.NormalizedInfinityRatioVariation

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4700 in
set_option maxHeartbeats 19000000 in
/-- A normalized tangent divisor with a curve image cannot have four
maximal poles and two adjacent vanishing signed lengths. -/
theorem reducedField_normalized_infinite_adjacent_tangent_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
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
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (a b : Fin 6) (hab : a ≠ b)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)
    (hPoles : ∀ v, v ≠ a → v ≠ b →
      normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some v)) ≠ 0)
    (hZeros : ∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : Localization.AtPrime p,
      f r = algebraMap K L (coords (some v)) ∧ IsLocalRing.residue _ r = 0)
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ) (c : Localization.AtPrime p)
    (hReg : ∀ a, f z ^ m * D (f a) ∈ f.range)
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f a) = f (u : Localization.AtPrime p))
    (hTan : f z ^ m * D (f z) = f (z * c)) :
    False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let ρ := IsLocalRing.residue A
  obtain ⟨pivot, n, u, r, _, hn, hPivot, hr, hRes⟩ :=
    normalized_infinite_reference_scale coords hOne hChart p f hfC z hz hInfinite
  have hUnits (v : Fin 6) (hva : v ≠ a) (hvb : v ≠ b) : IsUnit (r v) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    exact right_ne_zero_of_mul ((hRes v) ▸ hPoles v hva hvb)
  let k := (fourPairs pivot).1
  let l := (fourPairs pivot).2
  have hPairs : ∀ v : Fin 6, (fourPairs v).1 ≠ (fourPairs v).2 := by decide
  have hkl : k ≠ l := hPairs pivot
  letI : (q.reducedPhaseIdeal k l).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hkl
  let F := q.ReducedPhaseFunctionField k l
  let E : F ≃ₐ[ℂ] L := (q.reducedPhaseFunctionFieldFrameEquiv hij hkl).trans e
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hkl
  let f' : A →+* F := E.symm.toRingHom.comp f
  have hMap (r : A) : E (f' r) = f r := E.apply_symm_apply _
  have hE (v : Fin 6) : algebraMap K L (coords (some v)) = E (g (q.signedLength v)) := by
    change _ = e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl (g (q.signedLength v)))
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl, ← hCoords]
  letI : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℂ A := ((algebraMap C A).comp (algebraMap ℂ C)).toAlgebra
  letI : IsScalarTower ℂ R C := IsScalarTower.of_algebraMap_eq' rfl
  have hfK (x : ℂ) : f (algebraMap ℂ A x) = algebraMap ℂ L x := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R x))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L x).symm
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hfC
  letI : Algebra A F := f'.toAlgebra
  letI : @IsScalarTower ℂ A F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => E.injective (by
      change E (algebraMap ℂ F x) = E (f' (algebraMap ℂ A x))
      rw [E.commutes, hMap, hfK]))
  letI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (E.symm.injective.comp (IsFractionRing.injective A L))
  letI : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨u, v, _, huv⟩ := IsFractionRing.div_surjective (A := A) (E x)
    refine ⟨u, v, E.injective ?_⟩
    change E x = E (f' u / f' v)
    rw [map_div₀ E, hMap, hMap]
    exact huv.symm
  let D' := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl
  have hED (x : F) : D (E x) = E (D' x) := by
    change D (e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl x)) =
      e (q.reducedPhaseFunctionFieldFrameEquiv hij hkl (D' x))
    rw [hD, q.reducedPhaseFieldDerivation_changeFrame ho hc ⟨t₀, ht₀⟩ hij hkl]
  have hScale (x : A) : E (f' z ^ m * D' (f' x)) = f z ^ m * D (f x) := by
    rw [map_mul E, map_zpow₀ E, hMap, ← hED, hMap]
  have hReg' (x : A) : f' z ^ m * D' (f' x) ∈ f'.range := by
    obtain ⟨y, hy⟩ := hReg x
    exact ⟨y, E.injective ((hMap y).trans (hy.trans (hScale x).symm))⟩
  have hTan' : f' z ^ m * D' (f' z) = f' (z * c) :=
    E.injective ((hScale z).trans (hTan.trans (hMap (z * c)).symm))
  have hr' (v : Fin 6) : f' (r v) = f' z ^ n * g (q.signedLength v) := by
    apply E.injective
    rw [hMap, map_mul E, map_pow E, hMap, ← hE]
    exact hr v
  have hRef : ∃ u : Aˣ, f' (u : A) = f' z ^ n *
      g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (k, l))) := by
    exact ⟨u⁻¹, (congrArg f' hPivot).symm.trans (hr' pivot)⟩
  have hZero (v : Fin 6) (hv : v ∈ ({a, b} : Finset (Fin 6))) :
      ∃ u : A, ρ u = 0 ∧ f' u = g (q.signedLength v) := by
    obtain ⟨u, hu, huρ⟩ := hZeros v hv
    exact ⟨u, huρ, E.injective ((hMap u).trans (hu.trans (hE v)))⟩
  letI : Algebra.FiniteType ℂ R := projectiveChartRing_finiteType coords chart
  letI : Module.Finite R C := finite_integralClosure_of_affine_domain ℂ R K L
  letI : Algebra.FiniteType ℂ C := Algebra.FiniteType.trans ‹Algebra.FiniteType ℂ R› inferInstance
  let B₀ := C ⧸ p
  let K₀ := IsLocalRing.ResidueField A
  letI : IsScalarTower ℂ C K₀ := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower ℂ B₀ K₀ := IsScalarTower.of_algebraMap_eq fun a => by
    calc
      algebraMap ℂ K₀ a = algebraMap C K₀ (algebraMap ℂ C a) := IsScalarTower.algebraMap_apply ℂ C K₀ a
      _ = algebraMap B₀ K₀ (algebraMap C B₀ (algebraMap ℂ C a)) := IsScalarTower.algebraMap_apply C B₀ K₀ _
      _ = algebraMap B₀ K₀ (algebraMap ℂ B₀ a) :=
        congrArg (algebraMap B₀ K₀) (IsScalarTower.algebraMap_apply ℂ C B₀ a).symm
  have hpDim : ringKrullDim B₀ = 1 := (ringKrullDim_quotient_eq_of_integral (R := R) p).trans hImage
  have hDim : Algebra.trdeg ℂ K₀ ≤ 1 := (affine_residueField_trdeg_one p hpDim).le
  let fA := IsScalarTower.toAlgHom ℂ A F
  have hfA : Function.Injective fA := IsFractionRing.injective A F
  let D₀ := regularDerivationRestrict fA hfA (f' z ^ m • D') hReg'
  have hD₀ (a : A) : f' (D₀ a) = f' z ^ m * D' (f' a) :=
    regularDerivationRestrict_apply fA hfA (f' z ^ m • D') hReg' a
  have hDz : D₀ z = z * c := hfA ((hD₀ z).trans hTan')
  have hPrimA : ∃ a, IsUnit (D₀ a) := by
    obtain ⟨v, w, hw⟩ := hPrimitive
    have hw' : f' z ^ m * D' (f' v) = f' (w : A) :=
      E.injective ((hScale v).trans (hw.trans (hMap (w : A)).symm))
    have hDV : D₀ v = (w : A) := hfA ((hD₀ v).trans hw')
    exact ⟨v, hDV.symm ▸ w.isUnit⟩
  obtain ⟨d₀, hdNZ, hd₀⟩ := exists_nonzero_residue_derivation D₀ hz ⟨c, hDz⟩ hPrimA
  have hVar := normalized_infinite_scaled_length_ratio_varies coords p hImage hInfinite pivot u r hPivot hRes
    (inferInstance : Algebra.FiniteType ℂ C) d₀ hdNZ
  exact q.reducedField_tangent_adjacent_four_poles_false (B₀ := B₀) hkl ho hc ht₀ hcenter hI
    D₀ d₀ hd₀ hDim hz m c n hn r a b pivot hab hAdj hD₀ hDz hr' hRef hUnits
    (hZero a (Finset.mem_insert_self _ _)) (hZero b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hVar

end

end SaariVerification.NewtonianTrajectory
