import SaariVerification.ReducedNormalizedNontrueTriangle
import SaariVerification.ReducedNormalizedTrueTriangle
import SaariVerification.ReducedNormalizedAlternatingPath
import SaariVerification.ReducedNormalizedAttachedTriangle
import SaariVerification.FiniteTrueTriangleLabeling
import SaariVerification.FiniteBoundaryLabeling

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 4300000 in
private theorem finite_patterns_of_fraction_equiv
    {A L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Field L] [Algebra ℂ L] (hij : i ≠ j)
    (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (f : A →ₐ[ℂ] L) (hf : Function.Injective f)
    (hFrac : letI : Algebra A L := f.toRingHom.toAlgebra; IsFractionRing A L)
    (hReference : (e (q.signedDistanceFieldToReducedPhaseFunctionField hij
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j)))))⁻¹ ∈ f.toRingHom.range)
    (r : Fin 6 → A)
    (hLength : ∀ a, f (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (hNonconst : ∃ a, IsLocalRing.residue A (r a) ∉ (algebraMap ℂ (IsLocalRing.ResidueField A)).range)
    (hThree : letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) :
    let F := IsLocalRing.ResidueField A
    letI : DecidableEq F := Classical.decEq F
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let ρ := IsLocalRing.residue A
    let η := algebraMap ℂ A Complex.I
    ∃ (x y : Fin 4 → A) (order : Equiv.Perm (Fin 4)),
      (∀ a, f (x a) = e (v (.inl (0, a)))) ∧ (∀ a, f (y a) = e (v (.inl (1, a)))) ∧
      let u (a : Fin 4) := ρ (x a + η * y a)
      let v' (a : Fin 4) := ρ (x a - η * y a)
      let mask (w : Fin 4 → F) :=
        EdgeMask.ofCoordinates (w (order 0)) (w (order 1)) (w (order 2)) (w (order 3))
      (∀ a, (ρ (r a)) ^ 2 =
        (u (fourPairs a).1 - u (fourPairs a).2) * (v' (fourPairs a).1 - v' (fourPairs a).2)) ∧
      ((mask u, mask v') ∈ EdgeMask.finiteDivisorPatterns ∨ (mask v', mask u) ∈ EdgeMask.finiteDivisorPatterns) := by
  intro F v ρ η
  letI : DecidableEq F := Classical.decEq F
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
  let s := q.signedDistanceFieldToReducedPhaseFunctionField hij
  have hr (a : Fin 6) : g (r a) = s (q.signedLength a) :=
    e.injective ((hg _).trans (hLength a))
  have hRef : (s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹ ∈ g.toRingHom.range := by
    obtain ⟨a, ha⟩ := hReference
    refine ⟨a, e.injective ?_⟩
    change e (g a) = e ((s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (i, j))))⁻¹)
    rw [hg, map_inv₀]
    exact ha
  have hDistances (a d : Fin 4) :
      s (algebraMap _ q.SignedDistanceField (q.signedCoordinate (a, d))) ∈ g.toRingHom.range := by
    rcases fourPairs_exhaustive a d with h | ⟨edge, h | h⟩
    · subst d
      rw [q.signedCoordinate_self, map_zero, map_zero]
      exact g.toRingHom.range.zero_mem
    · rw [← h]
      exact ⟨r edge, hr edge⟩
    · rw [q.signedCoordinate_comm, ← h]
      exact ⟨r edge, hr edge⟩
  have hp := q.reduced_positions_regular_of_signedDistances hij hcenter hI A
    (fun p => hDistances p.1 p.2) hRef
  have hx (a : Fin 4) : ∃ x : A, g x = v (.inl (0, a)) := (hp a).1
  have hy (a : Fin 4) : ∃ y : A, g y = v (.inl (1, a)) := (hp a).2
  choose x hx using hx
  choose y hy using hy
  obtain ⟨hSq, hSum⟩ := q.finite_boundary_residue_geometry hij hcenter hI g hgInj x y r hx hy hr
  let u (a : Fin 4) := ρ (x a + η * y a)
  let w (a : Fin 4) := ρ (x a - η * y a)
  have hI₀ : ((4 * q.moment t₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (q.moment_positive ht₀)).ne'
  obtain ⟨order, hPatterns⟩ := circular_residue_divisor_patterns u w (fun a => ρ (r a))
    hSq hI₀ hSum hNonconst hThree
  exact ⟨x, y, order, fun a => (hg _).symm.trans (congrArg e (hx a)),
    fun a => (hg _).symm.trans (congrArg e (hy a)), hSq, hPatterns⟩

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 16000000 in
/-- At least three zero lengths are impossible on a finite normalized
tangent divisor with a curve image and a unit reference length. -/
theorem reducedField_normalized_finite_tangent_three_lengths_false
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
    (hThree : let A := Localization.AtPrime p
      letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let F := IsLocalRing.ResidueField A
    letI : DecidableEq F := Classical.decEq F
    let ρ := IsLocalRing.residue A
    let η := algebraMap ℂ A Complex.I
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    False := by
  intro R C A F ρ η v
  letI : DecidableEq F := Classical.decEq F
  let kA : Algebra ℂ A :=
    ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hChart hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  have hFrac : letI : Algebra A L := fA.toRingHom.toAlgebra; IsFractionRing A L :=
    fractionField_of_prime_localization p f hfC
  have hImage₀ : ringKrullDim (R ⧸ p.under R) ≠ 0 := by rw [hImage]; decide
  have hNonconst := normalized_chart_exists_nonconstant_affine_residue coords hOne hChart
    p hImage₀ f hf hfC r hLength
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain : IsDomain A := IsLocalization.isDomain_of_local_atPrime hp
  obtain ⟨x, y, order, hx, hy, hSq, hPatterns⟩ :=
    @finite_patterns_of_fraction_equiv times q _ _ i j _ A L hA hDomain hDvr kA _ _ hij e
      hcenter t₀ ht₀ hI fA hf hFrac hReference r (fun a => (hLength a).trans (hCoords a)) hNonconst hThree
  let u (a : Fin 4) := ρ (x a + η * y a)
  let w (a : Fin 4) := ρ (x a - η * y a)
  let mask (g : Fin 4 → F) :=
    EdgeMask.ofCoordinates (g (order 0)) (g (order 1)) (g (order 2)) (g (order 3))
  have hEliminate (U V : Fin 4 → F)
      (hSquare : ∀ a, (ρ (r a)) ^ 2 =
        (U (fourPairs a).1 - U (fourPairs a).2) * (V (fourPairs a).1 - V (fourPairs a).2))
      (hV : ∀ a d, ρ (x a) = ρ (x d) → ρ (y a) = ρ (y d) → V a = V d)
      (hMask : (mask U, mask V) = (⟨false, false, false, true, true, true⟩,
        ⟨false, false, false, false, false, false⟩)) : False := by
    obtain ⟨hZero, hUnits, hDistinct⟩ := isolated_nontrue_triangle_reindexed_data order U V
      (fun a => ρ (r a)) hSquare (congrArg Prod.fst hMask) (congrArg Prod.snd hMask)
    have hNontrue (x' y' : Fin 4 → A)
        (hx' : ∀ a, f (x' a) = e (v (.inl (0, a)))) (hy' : ∀ a, f (y' a) = e (v (.inl (1, a))))
        (a d : Fin 3) (had : a ≠ d) :
        ρ (x' (order a.succ)) ≠ ρ (x' (order d.succ)) ∨ ρ (y' (order a.succ)) ≠ ρ (y' (order d.succ)) := by
      have hX : x' = x := funext fun a => hf ((hx' a).trans (hx a).symm)
      have hY : y' = y := funext fun a => hf ((hy' a).trans (hy a).symm)
      rw [hX, hY]
      by_cases h : ρ (x (order a.succ)) = ρ (x (order d.succ))
      · exact Or.inr fun h' => had (hDistinct (hV _ _ h h'))
      · exact Or.inl h
    exact q.reducedField_normalized_finite_signed_tangent_nontrue_triangle_false hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
      hReference r hLength order hZero (fun a => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hUnits a)) hNontrue
  have hEliminateTrue (U V : Fin 4 → F) (η' : ℂ) (hη' : η' ^ 2 = -1)
      (hU : ∀ a, U a = ρ (x a + algebraMap ℂ A η' * y a))
      (hV : ∀ a, V a = ρ (x a - algebraMap ℂ A η' * y a))
      (hSquare : ∀ a, (ρ (r a)) ^ 2 =
        (U (fourPairs a).1 - U (fourPairs a).2) * (V (fourPairs a).1 - V (fourPairs a).2))
      (hMask : (mask U, mask V) = (⟨false, false, false, true, false, false⟩,
        ⟨false, false, false, true, true, true⟩)) : False := by
    obtain ⟨hTrue, hY₂, hY₃, hLarge, _, hZero, hUnits⟩ :=
      true_edge_triangle_reindexed_data order U V (fun a => ρ (r a)) hSquare
        (congrArg Prod.fst hMask) (congrArg Prod.snd hMask)
    exact q.reducedField_normalized_finite_signed_tangent_true_edge_triangle_false hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
      hReference r hLength order η' hη' hZero (fun a => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hUnits a))
      x y hx hy (by simpa only [hU] using hTrue) (by simpa only [hU] using hLarge)
      (by simpa only [hV] using hY₂) (by simpa only [hV] using hY₃)
  have hEliminatePath (U V : Fin 4 → F) (η' : ℂ) (hη' : η' ^ 2 = -1)
      (hU : ∀ a, U a = ρ (x a + algebraMap ℂ A η' * y a))
      (hV : ∀ a, V a = ρ (x a - algebraMap ℂ A η' * y a))
      (hSquare : ∀ a, (ρ (r a)) ^ 2 =
        (U (fourPairs a).1 - U (fourPairs a).2) * (V (fourPairs a).1 - V (fourPairs a).2))
      (hMask : (mask U, mask V) = (⟨true, false, false, false, false, true⟩,
        ⟨false, false, false, true, false, false⟩)) : False := by
    obtain ⟨hX₁, hX₃, hY₂, hP, hH, hQ, hZero, hUnits⟩ :=
      alternating_path_reindexed_data order U V (fun a => ρ (r a)) hSquare
        (congrArg Prod.fst hMask) (congrArg Prod.snd hMask)
    exact q.reducedField_normalized_finite_signed_tangent_path_false hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
      hReference r hLength order η' hη' hZero (fun a => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hUnits a))
      x y hx hy (by simpa only [hU] using hX₁) (by simpa only [hU] using hX₃)
      (by simpa only [hV] using hY₂) (by simpa only [hV] using hP)
      (by simpa only [hU] using hH) (by simpa only [hV] using hQ)
  have hEliminateAttached (U V : Fin 4 → F) (η' : ℂ) (hη' : η' ^ 2 = -1)
      (hU : ∀ a, U a = ρ (x a + algebraMap ℂ A η' * y a))
      (hV : ∀ a, V a = ρ (x a - algebraMap ℂ A η' * y a))
      (hSquare : ∀ a, (ρ (r a)) ^ 2 =
        (U (fourPairs a).1 - U (fourPairs a).2) * (V (fourPairs a).1 - V (fourPairs a).2))
      (hMask : (mask U, mask V) = (⟨true, false, false, false, false, false⟩,
        ⟨false, false, false, true, true, true⟩)) : False := by
    obtain ⟨hX₁, hY₂, hY₃, hP, hQ, _, hW, hZero, hUnits⟩ :=
      attached_triangle_reindexed_data order U V (fun a => ρ (r a)) hSquare
        (congrArg Prod.fst hMask) (congrArg Prod.snd hMask)
    exact q.reducedField_normalized_finite_signed_tangent_attached_triangle_false hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
      hReference r hLength order η' hη' hZero (fun a => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hUnits a))
      x y hx hy (by simpa only [hU] using hX₁) (by simpa only [hV] using hY₂)
      (by simpa only [hV] using hY₃) (by simpa only [hU] using hP.symm)
      (by simpa only [hU] using hQ.symm) (by simpa only [hV] using hW)
  have hSwapSquare (a : Fin 6) : (ρ (r a)) ^ 2 =
      (w (fourPairs a).1 - w (fourPairs a).2) * (u (fourPairs a).1 - u (fourPairs a).2) :=
    (hSq a).trans (mul_comm _ _)
  have hNegativePlus (a : Fin 4) : w a = ρ (x a + algebraMap ℂ A (-Complex.I) * y a) := by
    simp only [w, η, map_neg, neg_mul, sub_eq_add_neg]
  have hNegativeMinus (a : Fin 4) : u a = ρ (x a - algebraMap ℂ A (-Complex.I) * y a) := by
    simp only [u, η, map_neg, neg_mul, sub_neg_eq_add]
  rcases hPatterns with h | h
  · rcases List.mem_cons.mp h with he | ht
    · exact hEliminate u w hSq (fun a d hx hy => by simp only [w, map_sub, map_mul, hx, hy]) he
    · rcases List.mem_cons.mp ht with he | ht
      · exact hEliminateTrue w u (-Complex.I) (by rw [neg_sq, Complex.I_sq])
          hNegativePlus hNegativeMinus hSwapSquare (congrArg Prod.swap he)
      · rcases List.mem_cons.mp ht with he | ht
        · exact hEliminateAttached w u (-Complex.I) (by rw [neg_sq, Complex.I_sq])
            hNegativePlus hNegativeMinus hSwapSquare (congrArg Prod.swap he)
        · exact hEliminatePath u w Complex.I Complex.I_sq (fun _ => rfl) (fun _ => rfl)
            hSq (List.mem_singleton.mp ht)
  · rcases List.mem_cons.mp h with he | ht
    · exact hEliminate w u hSwapSquare
        (fun a d hx hy => by simp only [u, map_add, map_mul, hx, hy]) he
    · rcases List.mem_cons.mp ht with he | ht
      · exact hEliminateTrue u w Complex.I Complex.I_sq (fun _ => rfl) (fun _ => rfl)
          hSq (congrArg Prod.swap he)
      · rcases List.mem_cons.mp ht with he | ht
        · exact hEliminateAttached u w Complex.I Complex.I_sq (fun _ => rfl) (fun _ => rfl)
            hSq (congrArg Prod.swap he)
        · exact hEliminatePath w u (-Complex.I) (by rw [neg_sq, Complex.I_sq])
            hNegativePlus hNegativeMinus hSwapSquare (List.mem_singleton.mp ht)

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 8000000 in
/-- The previous attached-triangle classification under the same finite
tangent hypotheses follows from exclusion of all collision patterns. -/
theorem reducedField_normalized_finite_tangent_remaining_patterns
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
    (hThree : let A := Localization.AtPrime p
      letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) :
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
    let F := IsLocalRing.ResidueField A
    letI : DecidableEq F := Classical.decEq F
    let ρ := IsLocalRing.residue A
    let η := algebraMap ℂ A Complex.I
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    ∃ (x y : Fin 4 → A) (order : Equiv.Perm (Fin 4)),
      (∀ a, f (x a) = e (v (.inl (0, a)))) ∧ (∀ a, f (y a) = e (v (.inl (1, a)))) ∧
      let u (a : Fin 4) := ρ (x a + η * y a)
      let w (a : Fin 4) := ρ (x a - η * y a)
      let mask (g : Fin 4 → F) :=
        EdgeMask.ofCoordinates (g (order 0)) (g (order 1)) (g (order 2)) (g (order 3))
      ((mask u, mask w) ∈ ((EdgeMask.finiteDivisorPatterns.drop 2).take 1) ∨
        (mask w, mask u) ∈ ((EdgeMask.finiteDivisorPatterns.drop 2).take 1)) := by
  exact (q.reducedField_normalized_finite_tangent_three_lengths_false hij e ho hc ht₀ hcenter hI hn
    coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m c hRegular hTangent hPrimitive
    hReference r hLength hThree).elim

end

end SaariVerification.NewtonianTrajectory
