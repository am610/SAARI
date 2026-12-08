import SaariVerification.ReducedAdjacentRelabel
import SaariVerification.AdjacentBoundaryLabeling

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 9200000 in
/-- Exactly two adjacent zero lengths are impossible on a finite
normalized curve divisor, in either case of the primitive scaling. -/
theorem reducedField_normalized_finite_signed_adjacent_false_reindexed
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
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℤ)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ Set.range f)
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f a) = f (u : Localization.AtPrime p))
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ Set.range f)
    (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (a b : Fin 6) (hab : a ≠ b)
    (hAdjacent : (fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
      (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2)
    (hZero : IsLocalRing.residue (Localization.AtPrime p) (r a) = 0)
    (hUnits : ∀ v, v ≠ a → v ≠ b → IsUnit (r v)) : False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (x : ℂ) : f (algebraMap ℂ A x) = algebraMap ℂ L x := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R x))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L x).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  obtain ⟨zD, hzD⟩ := hRegular z
  have hBehavior : (∃ c : A, f z ^ m * D (f z) = f (z * c) ∧
      ∃ a, ∃ s : A, IsUnit s ∧ f s = f z ^ m * D (f (r a))) ∨
      ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) := by
    by_cases hUnit : IsUnit zD
    · exact Or.inr ⟨hUnit.unit, hzD.symm.trans (congrArg f hUnit.unit_spec.symm)⟩
    have hzDMax : zD ∈ IsLocalRing.maximalIdeal A := by
      apply Classical.byContradiction
      intro hNo
      exact hUnit (IsLocalRing.not_mem_maximalIdeal.mp hNo)
    have hSpan : IsLocalRing.maximalIdeal A = Ideal.span {z} :=
      @Irreducible.maximalIdeal_eq A (OreLocalization.instCommRing (S := p.primeCompl))
        (IsLocalization.isDomain_of_local_atPrime hp) hDvr z hz
    obtain ⟨c, hC⟩ := Ideal.mem_span_singleton.mp (hSpan ▸ hzDMax)
    have hT : f z ^ m * D (f z) = f (z * c) := hzD.symm.trans (congrArg f hC)
    let Δ : Derivation ℂ L L := (f z ^ m) • D
    have hΔ (x : L) : Δ x = f z ^ m * D x := rfl
    have hReg (x : A) : f z ^ (0 : ℕ) * Δ (f x) ∈ f.range := by
      simpa only [pow_zero, one_mul, hΔ] using hRegular x
    have hTan : f z ^ (0 : ℕ) * Δ (f z) = f (z * c) := by
      simpa only [pow_zero, one_mul, hΔ] using hT
    have hPrim : ∃ x : A, ∃ u : Aˣ, f z ^ (0 : ℕ) * Δ (f x) = f (u : A) := by
      simpa only [pow_zero, one_mul, hΔ] using hPrimitive
    obtain ⟨l, s, hs, hv⟩ := normalized_chart_primitive_affine_derivative_isUnit coords hOne hGen hChart
      p hImage f hf hfC r hLength Δ z hz 0 hReg c hTan hPrim
    exact Or.inl ⟨c, hT, l, s, hs, by simpa only [pow_zero, one_mul, hΔ] using hv⟩
  obtain ⟨order, ha, hb⟩ := adjacent_four_edges_reindexed a b hab hAdjacent
  exact q.reducedField_finite_adjacent_reindexed_of_fraction_field_equiv hij e ho hc ht₀ hcenter hI hn
    D hD fA hf hFrac z hz m hRegular hReference r (fun x => (hLength x).trans (hCoords x)) order
    (by rw [ha]; exact (IsLocalRing.residue_eq_zero_iff _).mp hZero)
    (by simpa only [ha, hb] using hUnits) hBehavior

end

end SaariVerification.NewtonianTrajectory
