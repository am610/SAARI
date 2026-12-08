import SaariVerification.NormalizedPrimitiveVariation
import SaariVerification.ReducedAdjacentFinite
import SaariVerification.ReducedDerivationNonzero
import SaariVerification.ReducedAdjacentTransverseSigned

/-!
At a finite normalized boundary a unit reference length supplies the
regular positions needed for the adjacent collision exclusion.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
/-- The adjacent exclusion transfers through an equivalent presentation
of the local fraction field and its derivation. -/
theorem reducedField_finite_adjacent_of_fraction_field_equiv
    {A L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (f : A →ₐ[ℂ] L) (hf : Function.Injective f)
    (hFrac : letI : Algebra A L := f.toRingHom.toAlgebra; IsFractionRing A L)
    (z : A) (hz : Irreducible z) (m : ℤ)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ Set.range f)
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a))
    (hBehavior : (∃ c : A, f z ^ m * D (f z) = f (z * c) ∧
      ∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ m * D (f (r a))) ∨
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) : False := by
  let L₀ := q.ReducedPhaseFunctionField i j
  let D₀ := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let g : A →ₐ[ℂ] L₀ := e.symm.toAlgHom.comp f
  have hg (a : A) : e (g a) = f a := e.apply_symm_apply _
  have hgInj : Function.Injective g := e.symm.injective.comp hf
  letI : Algebra A L := f.toRingHom.toAlgebra
  letI : IsFractionRing A L := hFrac
  letI : Algebra A L₀ := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A L₀ := IsScalarTower.of_algHom g
  letI : FaithfulSMul A L₀ := (faithfulSMul_iff_algebraMap_injective A L₀).mpr hgInj
  letI : IsFractionRing A L₀ := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective (A := A) (e x)
    refine ⟨a, b, e.injective ?_⟩
    change e x = e (g a / g b)
    rw [map_div₀ e, hg, hg]
    exact h.symm
  have hPull {x : L₀} (hx : e x ∈ Set.range f) : x ∈ g.toRingHom.range := by
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, e.injective ((hg b).trans hb)⟩
  have hScaled (a : A) : e (g z ^ m * D₀ (g a)) = f z ^ m * D (f a) := by
    rw [map_mul e, map_zpow₀ e, hg, ← hD, hg]
  have hRegular' (a : A) : g z ^ m * D₀ (g a) ∈ g.toRingHom.range :=
    hPull (hScaled a ▸ hRegular a)
  have hLength' (a : Fin 6) :
      g (r a) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a) :=
    e.injective ((hg _).trans (hLength a))
  have hRef : (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ g.toRingHom.range := by
    apply hPull
    rwa [map_inv₀ e]
  rcases hBehavior with ⟨c, hTangent, a, s, hs, hVar⟩ | ⟨u, hTransverse⟩
  · have hTangent' : g z ^ m * D₀ (g z) = g (z * c) := by
      apply e.injective
      rw [hScaled, hg, hTangent]
    have hVar' : g s = g z ^ m * D₀ (g (r a)) := by
      apply e.injective
      rw [hg, hScaled, hVar]
    exact q.reducedField_finite_signed_tangent_adjacent_false hij ho hc ht₀ hcenter hI hn z hz m c
      r hLength' hRef hRegular' hTangent' hZero hUnits ⟨a, s, hs, hVar'⟩
  · have hTransverse' : g z ^ m * D₀ (g z) = g (u : A) := by
      apply e.injective
      rw [hScaled, hg, hTransverse]
    exact q.reducedField_finite_signed_transverse_adjacent_false hij ho hc ht₀ hcenter hI hn z hz m
      r hLength' hRef hRegular' ⟨u, hTransverse'⟩ hZero hUnits

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2100000 in
/-- The finite adjacent exclusion on a normalized curve divisor with a
    unit reference length. The primitive scaling is allowed to have any
    integer exponent, as supplied directly by the discrete valuation. -/
theorem reducedField_normalized_finite_signed_tangent_adjacent_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ) (c : Localization.AtPrime p)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ Set.range f)
    (hTangent : f z ^ m * D (f z) = f (z * c))
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f a) = f (u : Localization.AtPrime p))
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → Localization.AtPrime p)
    (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal _)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) : False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  let Δ : Derivation ℂ L L := (f z ^ m) • D
  have hΔ (a : L) : Δ a = f z ^ m * D a := rfl
  have hRegular₀ (a : A) : f z ^ (0 : ℕ) * Δ (f a) ∈ f.range := by
    simpa only [pow_zero, one_mul, hΔ] using hRegular a
  have hTangent₀ : f z ^ (0 : ℕ) * Δ (f z) = f (z * c) := by
    simpa only [pow_zero, one_mul, hΔ] using hTangent
  have hPrimitive₀ : ∃ a, ∃ u : Aˣ, f z ^ (0 : ℕ) * Δ (f a) = f (u : A) := by
    simpa only [pow_zero, one_mul, hΔ] using hPrimitive
  obtain ⟨a, s, hs, hVar⟩ := normalized_chart_primitive_affine_derivative_isUnit coords hOne
    hGen hChart p hImage f hf hfC r hLength Δ z hz 0 hRegular₀ c hTangent₀ hPrimitive₀
  have hLength' (a : Fin 6) :
      fA (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)) :=
    (hLength a).trans (hCoords a)
  have hVar' : fA s = fA z ^ m * D (fA (r a)) := by
    simpa only [pow_zero, one_mul, hΔ] using hVar
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain := IsLocalization.isDomain_of_local_atPrime hp
  exact @reducedField_finite_adjacent_of_fraction_field_equiv times q _ _ i j _ A L hA hDomain hDvr kA _ _
    hij e ho hc t₀ ht₀ hcenter hI hn D hD fA hf hFrac z hz m hRegular hReference
    r hLength' hZero hUnits (Or.inl ⟨c, hTangent, a, s, hs, hVar'⟩)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1800000 in
/-- On a finite normalized curve divisor with the adjacent zero pair,
    the primitive scaling supplied by the valuation must be transverse. -/
theorem reducedField_normalized_finite_signed_adjacent_transverse
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → Localization.AtPrime p)
    (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal _)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) :
    ∃ z : Localization.AtPrime p, Irreducible z ∧ ∃ m : ℤ,
      (∀ a, f z ^ m * D (f a) ∈ Set.range f) ∧
      ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f z) = f (u : Localization.AtPrime p) := by
  have hNZ : D ≠ 0 := by
    intro hZeroD
    apply q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    ext x
    apply e.injective
    rw [← hD, hZeroD, Derivation.zero_apply, Derivation.zero_apply, map_zero]
  obtain ⟨z, hz, m, hRegular, hPrimitive⟩ := normalized_chart_derivation_primitive coords hOne hChart
    hGen D hNZ p f hfC
  obtain ⟨a, ha⟩ := hRegular z
  let A := Localization.AtPrime p
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain := IsLocalization.isDomain_of_local_atPrime hp
  have hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z} :=
    @Irreducible.maximalIdeal_eq A hA hDomain hDvr z hz
  have hUnit : IsUnit a := by
    apply IsLocalRing.not_mem_maximalIdeal.mp
    intro hMax
    change a ∈ IsLocalRing.maximalIdeal A at hMax
    rw [hSpan, Ideal.mem_span_singleton] at hMax
    obtain ⟨c, hFactor⟩ := hMax
    have hTangent : f z ^ m * D (f z) = f (z * c) := ha.symm.trans (congrArg f hFactor)
    exact q.reducedField_normalized_finite_signed_tangent_adjacent_false hij e ho hc ht₀ hcenter
      hI hn coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent
      hPrimitive hReference r hLength hZero hUnits
  refine ⟨z, hz, m, hRegular, hUnit.unit, ?_⟩
  exact ha.symm.trans (congrArg f hUnit.unit_spec.symm)

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2400000 in
/-- A finite normalized curve divisor with exactly two adjacent zeros
    and a unit reference length is impossible. -/
theorem reducedField_normalized_finite_signed_adjacent_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hImage : ringKrullDim (projectiveChartRing ℂ coords chart ⧸
      p.under (projectiveChartRing ℂ coords chart)) = 1)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → Localization.AtPrime p)
    (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal _)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) : False := by
  obtain ⟨z, hz, m, hRegular, u, hTransverse⟩ :=
    q.reducedField_normalized_finite_signed_adjacent_transverse hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC hReference r hLength hZero hUnits
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  have hLength' (a : Fin 6) :
      fA (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)) :=
    (hLength a).trans (hCoords a)
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain := IsLocalization.isDomain_of_local_atPrime hp
  exact @reducedField_finite_adjacent_of_fraction_field_equiv times q _ _ i j _ A L hA hDomain hDvr kA _ _
    hij e ho hc t₀ ht₀ hcenter hI hn D hD fA hf hFrac z hz m hRegular hReference
    r hLength' hZero hUnits (Or.inr ⟨u, hTransverse⟩)

end

end SaariVerification.NewtonianTrajectory
