import SaariVerification.ReducedFiniteNontrueTriangle
import SaariVerification.NormalizedPrimitiveVariation
import SaariVerification.FiniteBoundaryLabeling

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 6500000 in
private theorem finite_nontrue_triangle_reindexed_of_fraction_equiv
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
    (order : Equiv.Perm (Fin 4)) (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (hPattern : let v := q.reducedFieldCoordinate (i := i) (j := j)
      let ρ := IsLocalRing.residue A
      ∀ x y : Fin 4 → A,
        (∀ a, f (x a) = e (v (.inl (0, a)))) → (∀ a, f (y a) = e (v (.inl (1, a)))) →
        letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
        let η := algebraMap ℂ A Complex.I
        let u (a : Fin 4) := ρ (x (order a) + η * y (order a))
        let v (a : Fin 4) := ρ (x (order a) - η * y (order a))
        let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
        let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
        let triple : EdgeMask := ⟨false, false, false, true, true, true⟩
        let discrete : EdgeMask := ⟨false, false, false, false, false, false⟩
        (g = triple ∧ h = discrete) ∨ (h = triple ∧ g = discrete))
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
  obtain ⟨_, hPositions⟩ :=
    q.reducedField_finite_signed_local_inputs hij ho hc ht₀ hcenter hI hn z hz m r hr hRef hReg
  have hx (a : Fin 4) : ∃ x : A, g x = q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a)) :=
    (hPositions a).1
  have hy (a : Fin 4) : ∃ y : A, g y = q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a)) :=
    (hPositions a).2
  choose x hx using hx
  choose y hy using hy
  have hCase := hPattern x y
    (fun a => (hg (x a)).symm.trans (congrArg e (hx a)))
    (fun a => (hg (y a)).symm.trans (congrArg e (hy a)))
  let K₀ := IsLocalRing.ResidueField A
  letI : DecidableEq K₀ := Classical.decEq _
  let η := algebraMap ℂ A Complex.I
  let ρ := IsLocalRing.residue A
  let plus (a : Fin 4) := ρ (x a + η * y a)
  let minus (a : Fin 4) := ρ (x a - η * y a)
  let edgeOrder := fourEdgeOrder order
  have hSq : ∀ e, ρ (r e) ^ 2 =
      (plus (fourPairs e).1 - plus (fourPairs e).2) * (minus (fourPairs e).1 - minus (fourPairs e).2) :=
    (q.finite_boundary_residue_geometry hij hcenter hI g hgInj x y r hx hy hr).1
  have hCart (u : Fin 4 → K₀) (hu : u = plus ∨ u = minus)
      (hInj : Function.Injective (fun a : Fin 3 => u (order a.succ)))
      (a d : Fin 3) (had : a ≠ d) : ρ (x (order a.succ)) ≠ ρ (x (order d.succ)) ∨
        ρ (y (order a.succ)) ≠ ρ (y (order d.succ)) := by
    by_cases hx₀ : ρ (x (order a.succ)) = ρ (x (order d.succ))
    · right
      intro hy₀
      apply had
      apply hInj
      rcases hu with rfl | rfl
      · simp only [plus, map_add, map_mul, hx₀, hy₀]
      · simp only [minus, map_sub, map_mul, hx₀, hy₀]
    · exact Or.inl hx₀
  have hData :
      (∀ a : Fin 3, ρ (r (edgeOrder (![3, 5, 4] a))) = 0) ∧
      (∀ a : Fin 3, ρ (r (edgeOrder (![0, 1, 2] a))) ≠ 0) ∧
      (∀ a d : Fin 3, a ≠ d → ρ (x (order a.succ)) ≠ ρ (x (order d.succ)) ∨
        ρ (y (order a.succ)) ≠ ρ (y (order d.succ))) := by
    rcases hCase with ⟨hp, hm⟩ | ⟨hm, hp⟩
    · obtain ⟨hZ, hNe, hInj⟩ :=
        isolated_nontrue_triangle_reindexed_data order plus minus (ρ ∘ r) hSq hp hm
      exact ⟨hZ, hNe, hCart minus (Or.inr rfl) hInj⟩
    · have hQ (a : Fin 6) := (hSq a).trans (mul_comm _ _)
      obtain ⟨hZ, hNe, hInj⟩ :=
        isolated_nontrue_triangle_reindexed_data order minus plus (ρ ∘ r) hQ hm hp
      exact ⟨hZ, hNe, hCart plus (Or.inl rfl) hInj⟩
  obtain ⟨hCollision, hOuter, hDist⟩ := hData
  have hUnits (a : Fin 3) : IsUnit (r (edgeOrder (![0, 1, 2] a))) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hOuter a)
  have hMove : ∃ j : Fin 3, a = edgeOrder (![0, 1, 2] j : Fin 6) := by
    by_contra hBad
    have hZero : IsLocalRing.residue A (r a) = 0 := by
      have hEq : edgeOrder (edgeOrder.symm a) = a := edgeOrder.apply_symm_apply a
      generalize ha : edgeOrder.symm a = b at hEq
      rw [← hEq]
      fin_cases b
      · exact (hBad ⟨0, hEq.symm⟩).elim
      · exact (hBad ⟨1, hEq.symm⟩).elim
      · exact (hBad ⟨2, hEq.symm⟩).elim
      · exact hCollision 0
      · exact hCollision 2
      · exact hCollision 1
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
  have hVarG : ∃ j : Fin 3, ∃ u : Aˣ, g (u : A) = g z ^ m * D₀ (g (r (edgeOrder (![0, 1, 2] j)))) := by
    refine ⟨a', hw.unit, e.injective ?_⟩
    rw [hw.unit_spec, hg, hScaled, ← ha', hVar']
  exact q.reducedField_finite_signed_tangent_nontrue_triangle_false_reindexed (B₀ := B₀)
    hij ho hc ht₀ hcenter hI hn hDim z hz m c order r x y hr hx hy hRef hReg hTangent'
    hCollision hUnits hDist hVarG


set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 10500000 in
/-- A finite normalized divisor with a curve image and primitive tangent
derivation cannot have the isolated nontrue triangle in any body order. -/
theorem reducedField_normalized_finite_signed_tangent_nontrue_triangle_false_of_matched_graph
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
    (order : Equiv.Perm (Fin 4)) (r : Fin 6 → Localization.AtPrime p) (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hPattern : let R := projectiveChartRing ℂ coords chart
      let C := integralClosure R L
      let A := Localization.AtPrime p
      letI : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
      letI : Algebra ℂ A := ((algebraMap C A).comp (algebraMap ℂ C)).toAlgebra
      let v := q.reducedFieldCoordinate (i := i) (j := j)
      let ρ := IsLocalRing.residue A
      ∀ x y : Fin 4 → A,
        (∀ a, f (x a) = e (v (.inl (0, a)))) → (∀ a, f (y a) = e (v (.inl (1, a)))) →
        letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
        let η := algebraMap ℂ A Complex.I
        let u (a : Fin 4) := ρ (x (order a) + η * y (order a))
        let v (a : Fin 4) := ρ (x (order a) - η * y (order a))
        let g := EdgeMask.ofCoordinates (u 0) (u 1) (u 2) (u 3)
        let h := EdgeMask.ofCoordinates (v 0) (v 1) (v 2) (v 3)
        let triple : EdgeMask := ⟨false, false, false, true, true, true⟩
        let discrete : EdgeMask := ⟨false, false, false, false, false, false⟩
        (g = triple ∧ h = discrete) ∨ (h = triple ∧ g = discrete)) :
    False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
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
  exact finite_nontrue_triangle_reindexed_of_fraction_equiv q (B₀ := B₀) hDim hij e ho hc ht₀ hcenter hI hn
    D hD fA hf hFrac z hz m c hRegular hTangent hReference order r
    (fun a => (hLength a).trans (hCoords a)) (fun x y hx hy => hPattern x y hx hy) a w hw hVar'

end

end SaariVerification.NewtonianTrajectory
