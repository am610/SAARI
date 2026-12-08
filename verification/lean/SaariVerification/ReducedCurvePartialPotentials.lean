import SaariVerification.ReducedCurveFiniteAdjacent

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 265000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 13000000 in
/-- If the distance curve has no zeros at infinity and its complementary
partial potential is nonconstant, its normalized phase curve has a finite
place where at least three signed lengths vanish. -/
theorem reducedField_curve_finite_triple_of_nonconstant_partialPotential
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (hDim : ((Algebra.trdeg ℂ q.SignedDistanceField).toNat : WithBot ℕ∞) = 1)
    (s : Fin 3) (hNC : q.complementaryPotential s ∉ (algebraMap ℂ q.SignedDistanceField).range) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    let coords := q.signedProjectiveCoordinates
    (∀ chart, coords chart ≠ 0 →
      let R := projectiveChartRing ℂ coords chart
      let C := integralClosure R L
      ∀ (p : Ideal C) (hp : p.IsPrime), letI : p.IsPrime := hp
      let A := Localization.AtPrime p
      letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
      letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
      p ≠ ⊥ → IsDiscreteValuationRing A →
      ∀ f : A →+* L, Function.Injective f →
        (∀ a : C, f (algebraMap C A a) = algebraMap C L a) →
        normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0 →
        ∀ e : Fin 6, (algebraMap K L (q.signedLength e))⁻¹ ∈ Set.range f) →
    ∃ chart, coords chart ≠ 0 ∧
      let R := projectiveChartRing ℂ coords chart
      let C := integralClosure R L
      ∃ (p : Ideal C) (hp : p.IsPrime), letI : p.IsPrime := hp
        let A := Localization.AtPrime p
        letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
        letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
        p ≠ ⊥ ∧ IsDiscreteValuationRing A ∧
        ∃ f : A →+* L, Function.Injective f ∧
          (∀ a : C, f (algebraMap C A a) = algebraMap C L a) ∧
          normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0 ∧
          ∃ a b d : Fin 6, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
            (algebraMap K L (q.signedLength a))⁻¹ ∉ Set.range f ∧
            (algebraMap K L (q.signedLength b))⁻¹ ∉ Set.range f ∧
            (algebraMap K L (q.signedLength d))⁻¹ ∉ Set.range f := by
  intro K L coords hInfinity
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances ho hc hcenter hij ht₀ hI
  obtain ⟨chart, hChart, p, hp, hp₀, hDvr, _, f, hfC, hPole⟩ :=
    exists_normalized_projective_discrete_pole (L := L) coords (e := none) rfl
      q.signedProjectiveCoordinates_generate hNC
  letI : p.IsPrime := hp
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  have hf : Function.Injective f := by
    letI : IsFractionRing R K := chart_isFractionRing coords (e := none) rfl hChart
      q.signedProjectiveCoordinates_generate
    letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
    letI : Algebra A L := f.toAlgebra
    let hFraction := @fractionField_of_prime_localization C L _ _ _ _ _ p hp f hfC
    letI : IsFractionRing A L := hFraction
    exact IsFractionRing.injective A L
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  obtain ⟨a, b, hab, ha, hb, hAdj⟩ := q.normalized_complementary_potential_pole_edges ht₀ hU p f hfC s hPole
  have hFinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0 :=
    fun h => ha (hInfinity chart hChart p hp hp₀ hDvr f hf hfC h a)
  refine ⟨chart, hChart, p, hp, hp₀, hDvr, f, hf, hfC, hFinite, a, b, ?_⟩
  apply Classical.byContradiction
  intro h
  have hOther (d : Fin 6) (had : d ≠ a) (hbd : d ≠ b) :
      (algebraMap K L (q.signedLength d))⁻¹ ∈ Set.range f :=
    Classical.byContradiction (fun hd => h ⟨d, hab, had.symm, hbd.symm, ha, hb, hd⟩)
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  exact q.reducedField_normalized_curve_finite_adjacent_false hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
    ho hc ht₀ hcenter hI hn D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate (fun _ => rfl)
    hChart p f hf hfC a b hab ha hAdj hOther hFinite hp₀ hDim

end

end SaariVerification.NewtonianTrajectory
