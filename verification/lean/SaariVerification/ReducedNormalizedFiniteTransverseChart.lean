import SaariVerification.ReducedFiniteTransverseSignedChart
import SaariVerification.ReducedSelectedFinitePole

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 285000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15100000 in
/-- The selected finite normalized divisor admits an inertial Laurent
chart with a varying signed length and at least three zero residues. -/
theorem reducedField_normalized_finite_transverse_chart_of_positive_image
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
      p.under (projectiveChartRing ℂ coords chart)) ≠ 0)
    (f : Localization.AtPrime p →+* L) (hf : Function.Injective f)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ) (u : (Localization.AtPrime p)ˣ)
    (hReg : ∀ a, f z ^ m * D (f a) ∈ f.range) (hTrans : f z ^ m * D (f z) = f (u : Localization.AtPrime p))
    (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hThree : let A := Localization.AtPrime p
      letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let F := IsLocalRing.ResidueField B
    letI : DecidableEq F := Classical.decEq F
    let t : F⸨X⸩ := HahnSeries.single 1 1
    let N := m.toNat + 1
    let ρ := PowerSeries.constantCoeff F
    ∃ (c : F⟦X⟧ˣ)
      (S : FiniteLaurentNewtonianSystem ℂ F
        (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩)) (0 : Derivation ℂ F F))
        (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
      (∀ a, ρ (S.edge a) = localPolynomialResidueAlgHom (k := ℂ) (IsLocalRing.residue A (r a))) ∧
      (∃ a, ρ (S.edge a) ∉ (algebraMap ℂ F).range) ∧
      3 ≤ (Finset.univ.filter (fun a => ρ (S.edge a) = 0)).card := by
  intro R C A B F t N ρ
  letI : DecidableEq F := Classical.decEq F
  letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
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
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hfC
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
  let b₀ := localPolynomialResidueAlgHom (k := ℂ) (A := A)
  obtain ⟨a, ha⟩ := normalized_chart_exists_nonconstant_affine_residue coords hOne hChart
    p hImage f hf hfC r hLength
  refine ⟨c, S, hR, ⟨a, ?_⟩, ?_⟩
  · rintro ⟨d, hd⟩
    apply ha
    refine ⟨d, b₀.injective ?_⟩
    change b₀ (algebraMap ℂ (IsLocalRing.ResidueField A) d) = b₀ (IsLocalRing.residue A (r a))
    have hRa : ρ (S.edge a) = b₀ (IsLocalRing.residue A (r a)) := hR a
    rw [b₀.commutes, ← hRa]
    exact hd
  · have hZeros : (Finset.univ.filter (fun a => ρ (S.edge a) = 0)) =
        Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hRa : ρ (S.edge a) = b₀ (IsLocalRing.residue A (r a)) := hR a
      rw [hRa]
      exact map_eq_zero_iff b₀ b₀.injective
    rw [hZeros]
    exact hThree


set_option synthInstance.maxHeartbeats 285000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15100000 in
/-- The specialization to a normalized divisor with a curve as its image. -/
theorem reducedField_normalized_finite_transverse_chart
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
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ) (u : (Localization.AtPrime p)ˣ)
    (hReg : ∀ a, f z ^ m * D (f a) ∈ f.range) (hTrans : f z ^ m * D (f z) = f (u : Localization.AtPrime p))
    (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hThree : let A := Localization.AtPrime p
      letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let F := IsLocalRing.ResidueField B
    letI : DecidableEq F := Classical.decEq F
    let t : F⸨X⸩ := HahnSeries.single 1 1
    let N := m.toNat + 1
    let ρ := PowerSeries.constantCoeff F
    ∃ (c : F⟦X⟧ˣ)
      (S : FiniteLaurentNewtonianSystem ℂ F
        (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩)) (0 : Derivation ℂ F F))
        (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
      (∀ a, ρ (S.edge a) = localPolynomialResidueAlgHom (k := ℂ) (IsLocalRing.residue A (r a))) ∧
      (∃ a, ρ (S.edge a) ∉ (algebraMap ℂ F).range) ∧
      3 ≤ (Finset.univ.filter (fun a => ρ (S.edge a) = 0)).card :=
  q.reducedField_normalized_finite_transverse_chart_of_positive_image hij e ho hc ht₀ hcenter hI hn
    coords hOne hGen hCoords D hD hChart p (by rw [hImage]; decide) f hf hfC
    z hz m u hReg hTrans r hLength hThree

end

end SaariVerification.NewtonianTrajectory
