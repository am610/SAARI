import SaariVerification.ReducedFiniteAttachedTriangle
import SaariVerification.NormalizedPrimitiveVariation

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 6500000 in
private theorem finite_attached_triangle_of_fraction_equiv
    {A B₀ L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [CommRing B₀] [IsDomain B₀] [Algebra ℂ B₀] [Algebra.FiniteType ℂ B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower ℂ B₀ (IsLocalRing.ResidueField A)] [Field L] [Algebra ℂ L]
    (hDim : Algebra.trdeg ℂ (IsLocalRing.ResidueField A) ≤ 1)
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (f : A →ₐ[ℂ] L) (hf : Function.Injective f)
    (hFrac : letI : Algebra A L := f.toRingHom.toAlgebra; IsFractionRing A L)
    (z : A) (hz : Irreducible z) (m : ℤ) (c : A)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hTangent : f z ^ m * D (f z) = f (z * c))
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ f.toRingHom.range)
    (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (order : Equiv.Perm (Fin 4)) (η : ℂ) (hη : η ^ 2 = -1)
    (hCollision : ∀ a : Fin 4,
      IsLocalRing.residue A (r (fourEdgeOrder order (![3, 4, 5, 0] a))) = 0)
    (hOuter : ∀ a : Fin 2, IsUnit (r (fourEdgeOrder order (![1, 2] a))))
    (x y : Fin 4 → A)
    (hx : ∀ a, f (x a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a))))
    (hy : ∀ a, f (y a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a))))
    (hX₁ : IsLocalRing.residue A (x (order 0) + algebraMap ℂ A η * y (order 0)) =
      IsLocalRing.residue A (x (order 1) + algebraMap ℂ A η * y (order 1)))
    (hY₂ : IsLocalRing.residue A (x (order 1) - algebraMap ℂ A η * y (order 1)) =
      IsLocalRing.residue A (x (order 2) - algebraMap ℂ A η * y (order 2)))
    (hY₃ : IsLocalRing.residue A (x (order 1) - algebraMap ℂ A η * y (order 1)) =
      IsLocalRing.residue A (x (order 3) - algebraMap ℂ A η * y (order 3)))
    (hP : IsLocalRing.residue A (x (order 2) + algebraMap ℂ A η * y (order 2)) ≠
      IsLocalRing.residue A (x (order 1) + algebraMap ℂ A η * y (order 1)))
    (hQ : IsLocalRing.residue A (x (order 3) + algebraMap ℂ A η * y (order 3)) ≠
      IsLocalRing.residue A (x (order 1) + algebraMap ℂ A η * y (order 1)))
    (hW : IsLocalRing.residue A (x (order 0) - algebraMap ℂ A η * y (order 0)) ≠
      IsLocalRing.residue A (x (order 1) - algebraMap ℂ A η * y (order 1)))
    (a : Fin 6) (w : A) (hw : IsUnit w) (hVar' : f w = f z ^ m * D (f (r a))) :
    False := by
  let L₀ := q.ReducedPhaseFunctionField i j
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
  have hPull {a : L₀} (ha : e a ∈ Set.range f) : a ∈ g.toRingHom.range := by
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, e.injective ((hg b).trans hb)⟩
  let D₀ := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hScaled (a : A) : e (g z ^ m * D₀ (g a)) = f z ^ m * D (f a) := by
    rw [map_mul e, map_zpow₀ e, hg, ← hD, hg]
  have hReg (a : A) : g z ^ m * D₀ (g a) ∈ g.toRingHom.range :=
    hPull (hScaled a ▸ hRegular a)
  have hTangent' : g z ^ m * D₀ (g z) = g (z * c) := by
    apply e.injective
    rw [hScaled, hg, hTangent]
  have hRef : (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ g.toRingHom.range := by
    apply hPull
    rwa [map_inv₀ e]
  have hr (a : Fin 6) : g (r a) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a) :=
    e.injective ((hg _).trans (hLength a))
  have hx' (a : Fin 4) : g (x a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) :=
    e.injective ((hg _).trans (hx a))
  have hy' (a : Fin 4) : g (y a) = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) :=
    e.injective ((hg _).trans (hy a))
  let edgeOrder := fourEdgeOrder order
  have hMove : ∃ j : Fin 2, a = edgeOrder (![1, 2] j) := by
    by_contra hBad
    have hInner (l : Fin 6) (hl : ¬ ∃ j : Fin 2, l = (![1, 2] j : Fin 6)) :
        IsLocalRing.residue A (r (edgeOrder l)) = 0 := by
      fin_cases l
      · exact hCollision 3
      · exact (hl ⟨0, rfl⟩).elim
      · exact (hl ⟨1, rfl⟩).elim
      · exact hCollision 0
      · exact hCollision 1
      · exact hCollision 2
    have ha : ¬ ∃ j : Fin 2, edgeOrder.symm a = (![1, 2] j : Fin 6) := by
      rintro ⟨j, hj⟩
      exact hBad ⟨j, (edgeOrder.apply_symm_apply a).symm.trans (congrArg edgeOrder hj)⟩
    have hZero : IsLocalRing.residue A (r a) = 0 := by
      simpa only [Equiv.apply_symm_apply] using hInner (edgeOrder.symm a) ha
    let δ := regularDerivationRestrict g hgInj (g z ^ m • D₀) hReg
    have hδ (a : A) : g (δ a) = g z ^ m * D₀ (g a) :=
      regularDerivationRestrict_apply g hgInj (g z ^ m • D₀) hReg a
    have hδz : δ z = z * c := hgInj ((hδ z).trans hTangent')
    have hEq : δ (r a) = w := by
      apply hgInj
      apply e.injective
      rw [hδ, hScaled, hg, hVar']
    obtain ⟨b, hb⟩ : z ∣ r a := Ideal.mem_span_singleton.mp
      (hz.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff _).mp hZero)
    have hDvd : z ∣ δ (r a) := by
      rw [hb, δ.leibniz, smul_eq_mul, smul_eq_mul, hδz]
      exact dvd_add (dvd_mul_right _ _) ((dvd_mul_right z c).mul_left b)
    rw [hEq] at hDvd
    exact hz.not_isUnit (isUnit_of_dvd_unit hDvd hw)
  obtain ⟨a', ha'⟩ := hMove
  have hVarG : ∃ j : Fin 2, ∃ u : Aˣ, g (u : A) = g z ^ m * D₀ (g (r (edgeOrder (![1, 2] j)))) := by
    refine ⟨a', hw.unit, e.injective ?_⟩
    rw [hw.unit_spec, hg, hScaled, ← ha', hVar']
  have hOrders (a : Fin 4) : ∃ n : ℕ, ∃ u : Aˣ,
      0 < n ∧ r (edgeOrder (![3, 4, 5, 0] a)) = z ^ n * (u : A) := by
    let l := edgeOrder (![3, 4, 5, 0] a)
    have hl : r l ≠ 0 := by
      intro he
      have he' := hr l
      rw [he, map_zero] at he'
      exact (map_ne_zero_iff (q.signedDistanceFieldToReducedPhaseFunctionField hij)
        (q.signedDistanceFieldToReducedPhaseFunctionField hij).injective).mpr
        (q.signedLength_ne_zero ht₀ l) he'.symm
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl hz
    have hu' : r l = z ^ n * (u : A) := hu.trans (mul_comm _ _)
    have hn : 0 < n := by
      by_contra he
      have he' : n = 0 := by omega
      rw [he', pow_zero, one_mul] at hu'
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit)
        (hu' ▸ hCollision a)
    exact ⟨n, u, hn, hu'⟩
  choose orders units hPositive hFactors using hOrders
  exact q.reducedField_finite_signed_tangent_attached_triangle_false_reindexed (B₀ := B₀)
    hij ho hc ht₀ hcenter hI hn hDim z hz m c orders hPositive units order η hη r x y hr hx' hy'
    hRef hReg hTangent' hFactors hOuter hX₁ hY₂ hY₃ hP hQ hW hVarG

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 10500000 in
/-- A finite normalized divisor with a curve image and primitive tangent
derivation cannot carry an attached triangle. -/
theorem reducedField_normalized_finite_signed_tangent_attached_triangle_false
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
    (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (order : Equiv.Perm (Fin 4)) (η : ℂ) (hη : η ^ 2 = -1)
    (hCollision : ∀ a : Fin 4, IsLocalRing.residue (Localization.AtPrime p)
      (r (fourEdgeOrder order (![3, 4, 5, 0] a))) = 0)
    (hOuter : ∀ a : Fin 2, IsUnit (r (fourEdgeOrder order (![1, 2] a))))
    (x y : Fin 4 → Localization.AtPrime p)
    (hx : ∀ a, f (x a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a))))
    (hy : ∀ a, f (y a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)))) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let ρ := IsLocalRing.residue A
    let X (a : Fin 4) := ρ (x (order a) + algebraMap ℂ A η * y (order a))
    let Y (a : Fin 4) := ρ (x (order a) - algebraMap ℂ A η * y (order a))
    X 0 = X 1 → Y 1 = Y 2 → Y 1 = Y 3 → X 2 ≠ X 1 → X 3 ≠ X 1 → Y 0 ≠ Y 1 →
    False := by
  intro R C A ρ X Y hX₁ hY₂ hY₃ hP hQ hW
  let kC : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℂ C := kC
  let kA : Algebra ℂ A := ((algebraMap C A).comp (algebraMap ℂ C)).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsScalarTower ℂ R C := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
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
  let Δ : Derivation ℂ L L := (f z ^ m) • D
  have hΔ (a : L) : Δ a = f z ^ m * D a := rfl
  have hRegular₀ (a : A) : f z ^ (0 : ℕ) * Δ (f a) ∈ f.range := by
    simpa only [pow_zero, one_mul, hΔ] using hRegular a
  have hTangent₀ : f z ^ (0 : ℕ) * Δ (f z) = f (z * c) := by
    simpa only [pow_zero, one_mul, hΔ] using hTangent
  have hPrimitive₀ : ∃ a, ∃ u : Aˣ, f z ^ (0 : ℕ) * Δ (f a) = f (u : A) := by
    simpa only [pow_zero, one_mul, hΔ] using hPrimitive
  obtain ⟨a, w, hw, hVar⟩ := normalized_chart_primitive_affine_derivative_isUnit coords hOne
    hGen hChart p hImage f hf hfC r hLength Δ z hz 0 hRegular₀ c hTangent₀ hPrimitive₀
  have hVar' : f w = f z ^ m * D (f (r a)) := by
    simpa only [pow_zero, one_mul, hΔ] using hVar
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  exact finite_attached_triangle_of_fraction_equiv q (B₀ := B₀) hDim hij e ho hc ht₀ hcenter hI hn
    D hD fA hf hFrac z hz m c hRegular hTangent hReference r
    (fun a => (hLength a).trans (hCoords a)) order η hη hCollision hOuter
    x y hx hy hX₁ hY₂ hY₃ hP hQ hW a w hw hVar'

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 8800000 in
/-- The normalized tangent exclusion at a common signed-length order. -/
theorem reducedField_normalized_finite_signed_tangent_common_attached_triangle_false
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
    (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (order : Equiv.Perm (Fin 4)) (η : ℂ) (hη : η ^ 2 = -1)
    (s₀ : ℕ) (hs₀ : 0 < s₀) (units : Fin 4 → (Localization.AtPrime p)ˣ)
    (hFactors : ∀ a : Fin 4,
      r (fourEdgeOrder order (![3, 4, 5, 0] a)) = z ^ s₀ * (units a : Localization.AtPrime p))
    (hOuter : ∀ a : Fin 2, IsUnit (r (fourEdgeOrder order (![1, 2] a))))
    (x y : Fin 4 → Localization.AtPrime p)
    (hx : ∀ a, f (x a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a))))
    (hy : ∀ a, f (y a) = e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)))) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let ρ := IsLocalRing.residue A
    let X (a : Fin 4) := ρ (x (order a) + algebraMap ℂ A η * y (order a))
    let Y (a : Fin 4) := ρ (x (order a) - algebraMap ℂ A η * y (order a))
    X 0 = X 1 → Y 1 = Y 2 → Y 1 = Y 3 → X 2 ≠ X 1 → X 3 ≠ X 1 → Y 0 ≠ Y 1 →
    False := by
  intro R C A ρ X Y hX₁ hY₂ hY₃ hP hQ hW
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain : IsDomain A := IsLocalization.isDomain_of_local_atPrime hp
  have hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z} :=
    @Irreducible.maximalIdeal_eq A hA hDomain hDvr z hz
  have hzM : z ∈ IsLocalRing.maximalIdeal A :=
    hSpan.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzR : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hCollision (a : Fin 4) : ρ (r (fourEdgeOrder order (![3, 4, 5, 0] a))) = 0 := by
    rw [hFactors, map_mul, map_pow, hzR, zero_pow hs₀.ne', zero_mul]
  exact q.reducedField_normalized_finite_signed_tangent_attached_triangle_false hij e ho hc ht₀ hcenter hI hn
    coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
    hReference r hLength order η hη hCollision hOuter x y hx hy hX₁ hY₂ hY₃ hP hQ hW

end

end SaariVerification.NewtonianTrajectory
