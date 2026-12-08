import SaariVerification.ReducedInfinityTwoPole
import SaariVerification.NormalizedInfinityReference
import SaariVerification.NormalizedProjectiveCurvePlace
import SaariVerification.ReducedDerivationNonzero
import SaariVerification.ReducedPoleSpecialization

namespace SaariVerification.NewtonianTrajectory

open scoped LaurentSeries

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 20000000 in
/-- A normalized place at infinity on a nonrigid distance curve admits
a transverse circular Laurent chart preserving its maximal poles and zeros. -/
theorem reducedField_normalized_curve_infinity_laurent_chart_with_embedding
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
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hp₀ : p ≠ ⊥)
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0) :
    ∃ (B : Type) (bField : Field B),
    letI : Field B := bField
    ∃ (_bChar : CharZero B) (bAlg : Algebra ℂ B),
    letI : Algebra ℂ B := bAlg
    ∃ (n : ℕ) (m : ℤ) (c : B⸨X⸩) (I J U : B)
      (S : LaurentCircularNewtonianSystem B (scaledLaurentEuler c (0 : Derivation ℂ B B)) I J U)
      (x y : Fin 4 → B) (r : Fin 6 → B),
      I ≠ 0 ∧ 0 < n ∧ (∀ l < m, c.coeff l = 0) ∧ c.coeff m ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (x i)) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (y i)) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (r e)) ∧
      (∀ e, r e ≠ 0 ↔ normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e)) ≠ 0) ∧
      (∀ e, (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f → ((S.edge e)⁻¹).order < 0) ∧
      ∃ g : L →ₐ[ℂ] B⸨X⸩,
        (∀ e, S.edge e = g (algebraMap K L (coords (some e)))) ∧
        ∀ v : L, (∀ l < 0, (g v).coeff l = 0) ↔ v ∈ f.range := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  let hFraction := @fractionField_of_prime_localization C L _ _ _ _ _ p hp f hfC
  letI : IsFractionRing A L := hFraction
  have hDerivation : D ≠ 0 := by
    intro hz
    apply q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    ext x
    apply e₀.injective
    rw [← hD, hz, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  obtain ⟨z, m, u, hz, hReg, hTrans⟩ := normalized_curve_place_primitive_transverse coords hOne
    hGen hDim hChart p hp₀ f hfC D hDerivation
  obtain ⟨pivot, n, v, r, _, hn₀, hPivot, hr, hRes⟩ :=
    normalized_infinite_reference_scale coords hOne hChart p f hfC z hz hInfinite
  let ρ := IsLocalRing.residue A
  let k := (fourPairs pivot).1
  let l := (fourPairs pivot).2
  have hPairs : ∀ e : Fin 6, (fourPairs e).1 ≠ (fourPairs e).2 := by decide
  have hkl : k ≠ l := hPairs pivot
  letI : (q.reducedPhaseIdeal k l).IsPrime := q.reducedPhaseIdeal_isPrime ho hc ⟨t₀, ht₀⟩ hkl
  let F := q.ReducedPhaseFunctionField k l
  let E : F ≃ₐ[ℂ] L := (q.reducedPhaseFunctionFieldFrameEquiv hij hkl).trans e₀
  let f' : A →+* F := E.symm.toRingHom.comp f
  have hMap (a : A) : E (f' a) = f a := E.apply_symm_apply _
  letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  have hfK (c : ℂ) : f (algebraMap ℂ A c) = algebraMap ℂ L c := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R c))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L c).symm
  letI : Algebra A F := f'.toAlgebra
  letI : @IsScalarTower ℂ A F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun c => E.injective (by
      change E (algebraMap ℂ F c) = E (f' (algebraMap ℂ A c))
      rw [E.commutes, hMap, hfK]))
  letI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (E.symm.injective.comp (IsFractionRing.injective A L))
  letI : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨y, w, _, h⟩ := IsFractionRing.div_surjective (A := A) (E x)
    refine ⟨y, w, E.injective ?_⟩
    change E x = E (f' y / f' w)
    rw [map_div₀ E, hMap, hMap]
    exact h.symm
  let D' := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hkl
  have hED (x : F) : D (E x) = E (D' x) := by
    change D (e₀ (q.reducedPhaseFunctionFieldFrameEquiv hij hkl x)) =
      e₀ (q.reducedPhaseFunctionFieldFrameEquiv hij hkl (D' x))
    rw [hD, q.reducedPhaseFieldDerivation_changeFrame ho hc ⟨t₀, ht₀⟩ hij hkl]
  have hScale (x : A) : E (f' z ^ m * D' (f' x)) = f z ^ m * D (f x) := by
    rw [map_mul E, map_zpow₀ E, hMap, ← hED, hMap]
  have hReg' (x : A) : f' z ^ m * D' (f' x) ∈ f'.range := by
    obtain ⟨y, hy⟩ := hReg x
    exact ⟨y, E.injective ((hMap y).trans (hy.trans (hScale x).symm))⟩
  have hTrans' : f' z ^ m * D' (f' z) = f' (u : A) :=
    E.injective ((hScale z).trans (hTrans.trans (hMap u).symm))
  have hE (e : Fin 6) : E (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength e)) =
      algebraMap K L (coords (some e)) := by
    change e₀ (q.reducedPhaseFunctionFieldFrameEquiv hij hkl
      (q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength e))) = _
    rw [q.reducedPhaseFrameEquiv_signedDistances hij hkl, ← hCoords]
  have hr' (e : Fin 6) : f' (r e) = f' z ^ n * q.signedDistanceFieldToReducedPhaseFunctionField hkl (q.signedLength e) := by
    apply E.injective
    rw [hMap, map_mul E, map_pow E, hMap, hE]
    exact hr e
  have hRef : ∃ v : Aˣ, f' (v : A) = f' z ^ n * q.signedDistanceFieldToReducedPhaseFunctionField hkl
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (k, l))) :=
    ⟨v⁻¹, (congrArg f' hPivot).symm.trans (hr' pivot)⟩
  have hNZ (e : Fin 6) : ρ (r e) ≠ 0 ↔
      normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e)) ≠ 0 := by
    rw [hRes, mul_ne_zero_iff]
    exact ⟨fun h => ⟨(v.map ρ.toMonoidHom).ne_zero, h⟩, And.right⟩
  let B := IsLocalRing.ResidueField A
  letI : CharZero B := Algebra.charZero_of_charZero ℂ B
  have hI₀ : algebraMap ℂ B (q.moment t₀ : ℂ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℂ B) (algebraMap ℂ B).injective).mpr
      (Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne')
  obtain ⟨m', c, S, x, y, hc', hc₀, hX, hY, hR, hPole, hEmbedding⟩ := q.reducedField_transverse_infinity_circular_chart_with_embedding
    hkl ho hc ht₀ hcenter hI hz m u n hn₀ r hReg' hTrans' hr' hRef
  refine ⟨B, inferInstance, inferInstance, inferInstance, n, m', c, _, _, _, S, x, y, ρ ∘ r,
    hI₀, hn₀, hc', hc₀, hX, hY, hR, hNZ, ?_, ?_⟩
  · intro e he
    have he' : ¬ IsLocalization.IsInteger A ((algebraMap K L (coords (some e)))⁻¹) := he
    obtain ⟨s, hs⟩ := (ValuationRing.isInteger_or_isInteger A (algebraMap K L (coords (some e)))).resolve_right he'
    have hs' : f s = algebraMap K L (coords (some e)) := hs
    have hs₀ : ρ s = 0 := signedLength_residue_zero_of_reciprocal_pole f s (hs'.symm ▸ he)
    exact hPole e s (E.injective ((hMap s).trans (hs'.trans (hE e).symm))) hs₀
  · obtain ⟨g, hEdge, hLocal⟩ := hEmbedding
    refine ⟨g.comp E.symm.toAlgHom, ?_, ?_⟩
    · intro e
      change S.edge e = g (E.symm (algebraMap K L (coords (some e))))
      rw [← hE, E.symm_apply_apply, hEdge]
    · intro v
      change (∀ l < 0, (g (E.symm v)).coeff l = 0) ↔ v ∈ f.range
      rw [hLocal]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (hMap a).symm.trans ((congrArg E ha).trans (E.apply_symm_apply v))⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, E.injective ((hMap a).trans (ha.trans (E.apply_symm_apply v).symm))⟩

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 20000000 in
/-- A normalized place at infinity on a nonrigid distance curve admits
a transverse circular Laurent chart preserving its maximal poles and zeros. -/
theorem reducedField_normalized_curve_infinity_laurent_chart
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
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hp₀ : p ≠ ⊥)
    (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0) :
    ∃ (B : Type) (bField : Field B),
    letI : Field B := bField
    ∃ (_bChar : CharZero B) (bAlg : Algebra ℂ B),
    letI : Algebra ℂ B := bAlg
    ∃ (n : ℕ) (m : ℤ) (c : B⸨X⸩) (I J U : B)
      (S : LaurentCircularNewtonianSystem B (scaledLaurentEuler c (0 : Derivation ℂ B B)) I J U)
      (x y : Fin 4 → B) (r : Fin 6 → B),
      I ≠ 0 ∧ 0 < n ∧ (∀ l < m, c.coeff l = 0) ∧ c.coeff m ≠ 0 ∧
      (∀ i, LaurentTermAt (S.x i) (-(n : ℤ)) (x i)) ∧
      (∀ i, LaurentTermAt (S.y i) (-(n : ℤ)) (y i)) ∧
      (∀ e, LaurentTermAt (S.edge e) (-(n : ℤ)) (r e)) ∧
      (∀ e, r e ≠ 0 ↔ normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e)) ≠ 0) ∧
      ∀ e, (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f → ((S.edge e)⁻¹).order < 0 := by
  obtain ⟨B, hF, hChar, hAlg, n, m, c, I, J, U, S, x, y, r, hI', hn', hc, hc₀, hx, hy, hr, hRes, hPole, _⟩ :=
    q.reducedField_normalized_curve_infinity_laurent_chart_with_embedding hij
      e₀ ho hc ht₀ hcenter hI hn hDim D hD coords hOne hGen hCoords hChart p hp₀ f hfC hInfinite
  exact ⟨B, hF, hChar, hAlg, n, m, c, I, J, U, S, x, y, r, hI', hn', hc, hc₀, hx, hy, hr, hRes, hPole⟩

end

end SaariVerification.NewtonianTrajectory
