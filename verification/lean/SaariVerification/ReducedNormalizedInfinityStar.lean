import SaariVerification.NormalizedInfinityReference
import SaariVerification.ReducedInfinityStar
import SaariVerification.ReducedSelectedStarOnly

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4700 in
set_option maxHeartbeats 19000000 in
/-- A normalized maximal-pole star with two vanishing lengths would
give one of the excluded local Newtonian charts. -/
theorem reducedField_normalized_infinite_star_false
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
    (hZeros : ∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : Localization.AtPrime p,
      f r = algebraMap K L (coords (some v)) ∧ IsLocalRing.residue _ r = 0)
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ)
    (hReg : ∀ a, f z ^ m * D (f a) ∈ f.range)
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f a) = f (u : Localization.AtPrime p))
    (hMode : (∃ c : Localization.AtPrime p, f z ^ m * D (f z) = f (z * c)) ∨
      ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f z) = f (u : Localization.AtPrime p)) :
    let A := Localization.AtPrime p
    let c (v : Option (Fin 6)) := normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart v)
    letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
    let S := Finset.univ.filter fun v : Fin 6 => c (some v) ≠ 0
    S.card = 3 → (∃ center, ∀ v ∈ S, (fourPairs v).1 = center ∨ (fourPairs v).2 = center) → False := by
  intro A c S hSize hStar
  obtain ⟨center, hStar⟩ := hStar
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let ρ := IsLocalRing.residue A
  obtain ⟨pivot, n, u, r, _, hn, hPivot, hr, hRes⟩ :=
    normalized_infinite_reference_scale coords hOne hChart p f hfC z hz hInfinite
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
  have hPrim' : ∃ a, ∃ u : Aˣ, f' z ^ m * D' (f' a) = f' (u : A) := by
    obtain ⟨a, u, hu⟩ := hPrimitive
    exact ⟨a, u, E.injective ((hScale a).trans (hu.trans (hMap (u : A)).symm))⟩
  have hMode' : (∃ a : A, f' z ^ m * D' (f' z) = f' (z * a)) ∨
      ∃ u : Aˣ, f' z ^ m * D' (f' z) = f' (u : A) := by
    rcases hMode with ⟨a, ha⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨a, E.injective ((hScale z).trans (ha.trans (hMap (z * a)).symm))⟩
    · exact Or.inr ⟨u, E.injective ((hScale z).trans (hu.trans (hMap (u : A)).symm))⟩
  have hr' (v : Fin 6) : f' (r v) = f' z ^ n * g (q.signedLength v) := by
    apply E.injective
    rw [hMap, map_mul E, map_pow E, hMap, ← hE]
    exact hr v
  have hRef : ∃ u : Aˣ, f' (u : A) = f' z ^ n *
      g (algebraMap _ q.SignedDistanceField (q.signedCoordinate (k, l))) := by
    exact ⟨u⁻¹, (congrArg f' hPivot).symm.trans (hr' pivot)⟩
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
  have hSupport (v : Fin 6) : v ∈ S ↔ c (some v) ≠ 0 := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hZero (v : Fin 6) (hv : v ∈ ({a, b} : Finset (Fin 6))) : v ∉ S ∧ z ^ (n + 1) ∣ r v := by
    obtain ⟨w, hw, hwρ⟩ := hZeros v hv
    have hFactor : r v = z ^ n * w := by
      apply IsFractionRing.injective A L
      change f (r v) = f (z ^ n * w)
      rw [map_mul, map_pow, hw]
      exact hr v
    have hwIdeal : w ∈ Ideal.span {z} :=
      hz.maximalIdeal_eq ▸ (IsLocalRing.residue_eq_zero_iff w).mp hwρ
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hwIdeal
    constructor
    · intro h
      apply (hSupport v).mp h
      change normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some v)) = 0
      rw [hRes, hFactor, map_mul, hwρ, mul_zero, mul_zero]
    · refine ⟨q, ?_⟩
      rw [hFactor, hq, pow_succ, mul_assoc]
  have hOne' : c (some pivot) = 1 := by
    change normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some pivot)) = 1
    rw [hRes, hPivot, ← map_mul ρ, Units.mul_inv, map_one]
  let v : R →ₐ[ℂ] K₀ := { toRingHom := normalizedChartResidue coords chart p, commutes' := fun _ => rfl }
  have hKer : RingHom.ker v.toRingHom = p.under R := by
    change Ideal.comap (algebraMap R C) (Ideal.comap (algebraMap C A) (RingHom.ker ρ)) = p.under R
    rw [IsLocalRing.ker_residue, Localization.AtPrime.comap_maximalIdeal, Ideal.under_def]
  have hPositive : ringKrullDim (R ⧸ RingHom.ker v.toRingHom) ≠ 0 := by
    rw [hKer, hImage]
    decide
  obtain ⟨i, hi⟩ := exists_nonconstant_projectiveChartCoordinate coords chart v hPositive
  have hVar : ∃ i, c (some i) ∉ (algebraMap ℂ K₀).range := by
    cases i with
    | none => exact (hi ⟨0, (map_zero _).trans hInfinite.symm⟩).elim
    | some i => exact ⟨i, hi⟩
  have ha := hZero a (Finset.mem_insert_self _ _)
  have hb := hZero b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact q.reducedField_infinite_star_false (B₀ := B₀) hkl ho hc ht₀ hcenter hI hDim hz m n hn r
    u (fun i => c (some i)) pivot S hSize center hStar hReg' hPrim' hMode' hr' hRef hRes hSupport
    hOne' hVar ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2⟩

set_option synthInstance.maxHeartbeats 275000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 11000000 in
/-- A nonrigid centered trajectory with constant inertia cannot have
a two-dimensional distance coordinate ring. -/
theorem reducedField_distance_dimension_two_false
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (hDim : ringKrullDim q.DistanceCoordinateRing = 2) : False := by
  let K := q.SignedDistanceField
  let L := q.ReducedPhaseFunctionField i j
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances ho hc hcenter hij ht₀ hI
  let coords := q.signedProjectiveCoordinates
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  obtain ⟨chart, hChart, p, hp, hDvr, hImage, f, _, hfC, a, b, hab, hInf, hSize, hStar,
    hZeros, z, m, hz, hReg, hPrim, hMode⟩ := q.reducedField_exists_normalized_infinite_star_collision
      hij ho hc hcenter ht₀ hI hn hDim
  letI : p.IsPrime := hp
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  exact q.reducedField_normalized_infinite_star_false hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
    ho hc ht₀ hcenter hI D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate
    (fun _ => rfl) hChart p f hfC hImage hInf a b hab hZeros z hz m hReg hPrim hMode hSize hStar

end

end SaariVerification.NewtonianTrajectory
