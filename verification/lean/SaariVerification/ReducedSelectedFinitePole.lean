import SaariVerification.ReducedPoleSpecialization
import SaariVerification.ReducedAdjacentNormalizedRelabel
import SaariVerification.ReducedNormalizedFinitePatterns

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 17000000 in
/-- A selected complementary-potential pole in the finite chart
would have at least three zero lengths and a transverse primitive
derivation. A unit length supplies the reference frame. -/
theorem reducedField_normalized_selected_finite_transverse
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
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (a b : Fin 6) (hab : a ≠ b)
    (ha : (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f)
    (hb : (algebraMap K L (coords (some b)))⁻¹ ∉ Set.range f)
    (hAdj : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)
    (hFinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    let F := IsLocalRing.ResidueField A
    letI : DecidableEq F := Classical.decEq F
    ∃ r : Fin 6 → A, (∀ v, f (r v) = algebraMap K L (coords (some v))) ∧
      3 ≤ (Finset.univ.filter (fun v => IsLocalRing.residue A (r v) = 0)).card ∧
      ∃ z : A, Irreducible z ∧ ∃ m : ℤ,
        (∀ v, f z ^ m * D (f v) ∈ Set.range f) ∧
        ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) := by
  intro R C A F
  letI : DecidableEq F := Classical.decEq F
  let ρ := IsLocalRing.residue A
  obtain ⟨r, hr⟩ := normalized_finite_chart_affine_lifts coords hOne hChart p f hfC hFinite
  have ha₀ : ρ (r a) = 0 := signedLength_residue_zero_of_reciprocal_pole f (r a) ((hr a).symm ▸ ha)
  have hb₀ : ρ (r b) = 0 := signedLength_residue_zero_of_reciprocal_pole f (r b) ((hr b).symm ▸ hb)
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
  obtain ⟨z, hz, m, hRegular, hPrimitive⟩ := normalized_chart_derivation_primitive coords hOne hChart
    hGen D hNZ p f hfC
  let zeros := Finset.univ.filter (fun v : Fin 6 => ρ (r v) = 0)
  have hBoth : ({a, b} : Finset (Fin 6)) ⊆ zeros := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    apply Finset.mem_filter.mpr
    rcases hv with rfl | rfl
    · exact ⟨Finset.mem_univ _, ha₀⟩
    · exact ⟨Finset.mem_univ _, hb₀⟩
  have hThree : 3 ≤ zeros.card := by
    by_cases hThree : 3 ≤ zeros.card
    · exact hThree
    have hCard : zeros.card ≤ ({a, b} : Finset (Fin 6)).card := by
      simpa only [Finset.card_pair hab] using (show zeros.card ≤ 2 by omega)
    have hExact := (Finset.eq_of_subset_of_card_le hBoth hCard).symm
    have hUnits (v : Fin 6) (ha' : v ≠ a) (hb' : v ≠ b) : IsUnit (r v) := by
      have hNonzero : ρ (r v) ≠ 0 := by
        intro h
        have hMem : v ∈ zeros := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hExact, Finset.mem_insert, Finset.mem_singleton] at hMem
        exact hMem.elim ha' hb'
      exact (IsLocalRing.residue_ne_zero_iff_isUnit (r v)).mp hNonzero
    exact (q.reducedField_normalized_finite_signed_adjacent_false_reindexed hkl E ho hc ht₀ hcenter hI hn
      coords hOne hGen hE D hDE hChart
      p hImage f hf hfC z hz m hRegular hPrimitive hRef r hr a b hab hAdj ha₀ hUnits).elim
  obtain ⟨zD, hzD⟩ := hRegular z
  have hzDUnit : IsUnit zD := by
    apply IsLocalRing.not_mem_maximalIdeal.mp
    intro hMax
    have hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z} :=
      @Irreducible.maximalIdeal_eq A (OreLocalization.instCommRing (S := p.primeCompl))
        (IsLocalization.isDomain_of_local_atPrime hp) hDvr z hz
    obtain ⟨c, hC⟩ := Ideal.mem_span_singleton.mp (hSpan ▸ hMax)
    have hTan : f z ^ m * D (f z) = f (z * c) := hzD.symm.trans (congrArg f hC)
    exact q.reducedField_normalized_finite_tangent_three_lengths_false hkl E ho hc ht₀ hcenter hI hn
      coords hOne hGen hE D hDE hChart
      p hImage f hf hfC z hz m c hRegular hTan hPrimitive hRef r hr hThree
  exact ⟨r, hr, hThree, z, hz, m, hRegular, hzDUnit.unit,
    hzD.symm.trans (congrArg f hzDUnit.unit_spec.symm)⟩

end

end SaariVerification.NewtonianTrajectory
