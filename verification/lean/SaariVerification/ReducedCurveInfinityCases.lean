import SaariVerification.ReducedNormalizedInfinityTwoPole
import SaariVerification.ReducedNormalizedInfinityAdjacent
import SaariVerification.ProjectiveInfinityStar
import SaariVerification.SecondReciprocalPole

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 18000000 in
/-- A zero at infinity on a normalized distance curve has either a
three-pole star or four maximal poles with complementary zero edges. -/
theorem reducedField_normalized_curve_infinity_cases
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e₀ : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ((Algebra.trdeg ℂ K).toNat : WithBot ℕ∞) = 1)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e₀ x) = e₀ (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e₀ (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (I U : ℂ) (hInertia : (∑ a : Fin 6, coords (some a) ^ 2) = algebraMap ℂ K I)
    (hGram : doubledGram (coords (some 0) ^ 2) (coords (some 1) ^ 2) (coords (some 2) ^ 2)
      (coords (some 3) ^ 2) (coords (some 4) ^ 2) (coords (some 5) ^ 2) = 0)
    (hPotential : (∑ a : Fin 6, (coords (some a))⁻¹) = algebraMap ℂ K U)
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hp₀ : p ≠ ⊥)
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInf : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (hPole : ∃ e, (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f) :
    let ρ (e : Fin 6) := normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e))
    letI : DecidableEq (IsLocalRing.ResidueField (Localization.AtPrime p)) := Classical.decEq _
    let S := Finset.univ.filter (fun e => ρ e ≠ 0)
    (S.card = 3 ∧ ∃ c : Fin 4, ∀ e ∈ S, (fourPairs e).1 = c ∨ (fourPairs e).2 = c) ∨
    (S.card = 4 ∧ ∃ a b : Fin 6, a ≠ b ∧
      ¬ ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
        (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) ∧
      (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f ∧
      (algebraMap K L (coords (some b)))⁻¹ ∉ Set.range f ∧
      (∀ e, e ≠ a → e ≠ b → ρ e ≠ 0)) := by
  intro ρ S
  classical
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := @fractionField_of_prime_localization C L _ _ _ _ _ p hp f hfC
  have hf : Function.Injective f := IsFractionRing.injective A L
  let w (e : Fin 6) := (algebraMap K L (coords (some e)))⁻¹
  have hSum : (∑ e, w e) = algebraMap K L (algebraMap ℂ K U) := by
    simpa only [map_sum, map_inv₀, w] using congrArg (algebraMap K L) hPotential
  let B : Subring L := f.range
  have hPot : (∑ e, w e) ∈ B := by
    let t : R := algebraMap ℂ R U
    refine ⟨algebraMap C A (algebraMap R C t), ?_⟩
    rw [hSum, hfC, ← IsScalarTower.algebraMap_apply R C L, IsScalarTower.algebraMap_apply R K L]
    rfl
  obtain ⟨a, ha⟩ := hPole
  obtain ⟨b, hba, hb⟩ := exists_second_pole_of_sum_regular B w hPot a ha
  have hZero (e : Fin 6) (he : (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f) :
      ∃ v : A, f v = algebraMap K L (coords (some e)) ∧ IsLocalRing.residue A v = 0 := by
    have he' : ¬ IsLocalization.IsInteger A ((algebraMap K L (coords (some e)))⁻¹) := he
    obtain ⟨v, hv⟩ := (ValuationRing.isInteger_or_isInteger A (algebraMap K L (coords (some e)))).resolve_right he'
    have hv' : f v = algebraMap K L (coords (some e)) := hv
    exact ⟨v, hv', signedLength_residue_zero_of_reciprocal_pole f v (hv'.symm ▸ he)⟩
  have hProjZero (e : Fin 6) (he : (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f) : ρ e = 0 := by
    obtain ⟨v, hv, _⟩ := hZero e he
    exact normalized_infinite_chart_regular_affine_residue_zero coords hOne p f hf hfC hInf e ⟨v, hv⟩
  have h2 : 2 ≤ S.card := normalized_infinite_chart_at_least_two_nonzero coords hOne I hInertia hChart p hInf
  have hNotTwo : S.card ≠ 2 := by
    intro h
    obtain ⟨d, e, hde, he⟩ := Finset.card_eq_two.mp h
    have hSupport (c : Fin 6) : ρ c ≠ 0 ↔ c = d ∨ c = e := by
      have he' : c ∈ S ↔ c ∈ ({d, e} : Finset (Fin 6)) := Iff.of_eq (congrArg (c ∈ ·) he)
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] using he'
    exact q.reducedField_normalized_curve_infinite_two_poles_false hij e₀
      ho hc ht₀ hcenter hI hn hDim D hD coords hOne hGen hCoords hChart p hp₀ f hfC hInf d e hde hSupport ⟨a, ha⟩
  let rest := Finset.univ \ ({a, b} : Finset (Fin 6))
  have hSubset : S ⊆ rest := by
    intro e he
    have hNZ : ρ e ≠ 0 := (Finset.mem_filter.mp he).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hNZ (h.symm ▸ hProjZero a ha), fun h => hNZ (h.symm ▸ hProjZero b hb)⟩
  have hRestCard : rest.card = 4 := by
    dsimp only [rest]
    rw [Finset.card_sdiff (Finset.subset_univ _)]
    simp [hba.symm]
  have hLe : S.card ≤ 4 := (Finset.card_le_card hSubset).trans_eq hRestCard
  by_cases h3 : S.card = 3
  · exact Or.inl ⟨h3, normalized_infinite_three_poles_are_star coords hOne I hInertia hGram hChart p hInf h3⟩
  have h4 : S.card = 4 := by omega
  have hEq : S = rest := Finset.eq_of_subset_of_card_le hSubset (hRestCard.symm ▸ h4.ge)
  have hPoles (e : Fin 6) (hea : e ≠ a) (heb : e ≠ b) : ρ e ≠ 0 := by
    have he : e ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hea, heb]⟩
    have he' : e ∈ S := hEq.symm ▸ he
    exact (Finset.mem_filter.mp he').2
  refine Or.inr ⟨h4, a, b, hba.symm, ?_, ha, hb, hPoles⟩
  intro hAdjacent
  have hDerivation : D ≠ 0 := by
    intro hz
    apply q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    ext x
    apply e₀.injective
    rw [← hD, hz, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  obtain ⟨z, m, u, hz, hReg, hTrans⟩ := normalized_curve_place_primitive_transverse coords hOne
    hGen hDim hChart p hp₀ f hfC D hDerivation
  apply q.reducedField_normalized_infinite_adjacent_transverse_false hij e₀ ho hc ht₀ hcenter hI D hD
    coords hOne hGen hCoords hChart p f hfC hInf a b hba.symm hAdjacent hPoles _ z hz m u hReg hTrans
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · exact hZero _ ha
  · rw [Finset.mem_singleton.mp he]
    exact hZero b hb

end

end SaariVerification.NewtonianTrajectory
