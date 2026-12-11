import SaariVerification.ProjectiveInfinitySupport
import SaariVerification.AffinePole

namespace SaariVerification

noncomputable section

open scoped BigOperators

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 7000000 in
/-- At an infinite selected pole divisor there are three or four
maximal pole lengths. Two adjacent affine lengths vanish, and with
four maximal poles these are precisely the two remaining edges. -/
theorem normalized_infinite_support_of_adjacent_poles
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra K L] [FiniteDimensional K L]
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (v : ℂ) (hInertia : (∑ a : Fin 6, coords (some a) ^ 2) = algebraMap ℂ K v)
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (a b : Fin 6) (hab : a ≠ b)
    (ha : (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f)
    (hb : (algebraMap K L (coords (some b)))⁻¹ ∉ Set.range f) :
    let F := IsLocalRing.ResidueField (Localization.AtPrime p)
    letI : DecidableEq F := Classical.decEq F
    let S := Finset.univ.filter fun a : Fin 6 =>
      normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some a)) ≠ 0
    3 ≤ S.card ∧ S.card ≤ 4 ∧
      (∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : Localization.AtPrime p,
        f r = algebraMap K L (coords (some v)) ∧
        IsLocalRing.residue (Localization.AtPrime p) r = 0) ∧
      (S.card = 4 → S = Finset.univ \ ({a, b} : Finset (Fin 6))) := by
  intro F S
  letI : DecidableEq F := Classical.decEq F
  let A := Localization.AtPrime p
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hfC
  have hDim : ringKrullDim (R ⧸ p.under R) ≠ 0 := by rw [hImage]; decide
  have hLo : 3 ≤ S.card := normalized_infinite_chart_at_least_three_nonzero coords hOne
    v hInertia hChart p hDim hInfinite
  have hMarked (v : Fin 6) (h : (algebraMap K L ((coords (some v))))⁻¹ ∉ Set.range f) :
      v ∉ S ∧ ∃ r : A, f r = algebraMap K L ((coords (some v))) ∧ IsLocalRing.residue A r = 0 := by
    have hRecip : ¬ IsLocalization.IsInteger A ((algebraMap K L ((coords (some v))))⁻¹) := h
    have hReg : algebraMap K L ((coords (some v))) ∈ Set.range f :=
      (ValuationRing.isInteger_or_isInteger A (algebraMap K L ((coords (some v))))).resolve_right hRecip
    have hRes := normalized_infinite_chart_regular_affine_residue_zero coords hOne p f hf hfC hInfinite v hReg
    obtain ⟨r, hr⟩ := hReg
    refine ⟨fun hv => (Finset.mem_filter.mp hv).2 hRes, r, hr, ?_⟩
    by_contra hR
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit r).mp hR
    refine h ⟨↑u⁻¹, ?_⟩
    rw [← hr, ← hu, map_units_inv]
  obtain ⟨haS, haR⟩ := hMarked a ha
  obtain ⟨hbS, hbR⟩ := hMarked b hb
  have hSub : S ⊆ Finset.univ \ ({a, b} : Finset (Fin 6)) := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => haS (he ▸ hv), fun he => hbS (he ▸ hv)⟩
  have hSize : (Finset.univ \ ({a, b} : Finset (Fin 6))).card = 4 := by
    rw [Finset.card_sdiff (Finset.subset_univ _)]
    simp [hab]
  have hHi : S.card ≤ 4 := hSize ▸ Finset.card_le_card hSub
  refine ⟨hLo, hHi, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact haR
    · exact hbR
  · intro hCard
    apply Finset.eq_of_subset_of_card_le hSub
    rw [hCard, hSize]

end

end SaariVerification
