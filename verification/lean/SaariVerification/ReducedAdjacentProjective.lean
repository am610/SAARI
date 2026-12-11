import SaariVerification.NormalizedPrimitiveVariation
import SaariVerification.OrbitBoundaryDivisor
import SaariVerification.ReducedAdjacentHorizontal
import SaariVerification.ReducedAdjacentReciprocals

/-!
At a normalized projective boundary mapping to a curve, the signed
lengths detect variation in the primitive tangent direction.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
private theorem reducedField_finite_tangent_adjacent_of_field_equiv
    {A L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e x) = e (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (fA : A →ₐ[ℂ] L) (hf : Function.Injective fA)
    (z : A) (hz : Irreducible z) (m : ℕ) (c : A)
    (hRegular : ∀ a, fA z ^ m * D (fA a) ∈ fA.toRingHom.range)
    (hTangent : fA z ^ m * D (fA z) = fA (z * c))
    (hPositions : ∀ a, e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a))) ∈ fA.toRingHom.range ∧
      e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a))) ∈ fA.toRingHom.range)
    (r : Fin 6 → A)
    (hLength : ∀ a, fA (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal A)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a))
    (a : Fin 6) (s : A) (hs : IsUnit s) (hVar : fA s = fA z ^ m * D (fA (r a))) : False := by
  let D₀ := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let g := e.symm.toAlgHom.comp fA
  have hg (a : A) : e (g a) = fA a := e.apply_symm_apply _
  have hgInj : Function.Injective g := e.symm.injective.comp hf
  have hPull {x : q.ReducedPhaseFunctionField i j} (hx : e x ∈ fA.toRingHom.range) : x ∈ g.toRingHom.range := by
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, e.injective ((hg a).trans ha)⟩
  have hScaled (a : A) : e (g z ^ m * D₀ (g a)) = fA z ^ m * D (fA a) := by
    rw [map_mul e, map_pow e, hg, ← hD, hg]
  have hRegular' (a : A) : g z ^ m * D₀ (g a) ∈ g.toRingHom.range :=
    hPull (hScaled a ▸ hRegular a)
  have hTangent' : g z ^ m * D₀ (g z) = g (z * c) := by
    apply e.injective
    rw [hScaled, hg, hTangent]
  have hPositions' (a : Fin 4) := And.imp hPull hPull (hPositions a)
  have hLength' (a : Fin 6) :
      g (r a) = q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a) := by
    apply e.injective
    exact (hg _).trans (hLength a)
  have hVar' : g s = g z ^ m * D₀ (g (r a)) := by
    apply e.injective
    rw [hg, hScaled, hVar]
  exact q.reducedField_finite_tangential_adjacent_false hij ho hc ht₀ hcenter hI g hgInj z hz m c
    hPositions' hRegular' hTangent' r hLength' hZero
    (q.reduced_reciprocals_regular_except_adjacent hij g r hLength' hUnits) ⟨a, s, hs, hVar'⟩


set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2000000 in
/-- A finite normalized divisor with a curve image, a primitive tangent
    scaling, and only the adjacent zero edges `01` and `02` is impossible.
    The field isomorphism permits any presentation of the reduced field. -/
theorem reducedField_normalized_finite_tangent_adjacent_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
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
    (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℕ) (c : Localization.AtPrime p)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ f.range)
    (hTangent : f z ^ m * D (f z) = f (z * c))
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ, f z ^ m * D (f a) = f (u : Localization.AtPrime p))
    (hPositions : ∀ a, e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (0, a))) ∈ f.range ∧
      e (q.reducedFieldCoordinate (i := i) (j := j) (.inl (1, a))) ∈ f.range)
    (r : Fin 6 → Localization.AtPrime p)
    (hLength : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (hZero : r 0 ∈ IsLocalRing.maximalIdeal _)
    (hUnits : ∀ a, a ≠ (0 : Fin 6) → a ≠ 1 → IsUnit (r a)) : False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  let kA : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  letI : Algebra ℂ A := kA
  have hfK (a : ℂ) : f (algebraMap ℂ A a) = algebraMap ℂ L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap ℂ R a))) = _
    exact (hfC _).trans (IsScalarTower.algebraMap_apply ℂ K L a).symm
  let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := hfK }
  obtain ⟨a, s, hs, hVar⟩ := normalized_chart_primitive_affine_derivative_isUnit coords hOne
    hGen hChart p hImage f hf hfC r hLength D z hz m hRegular c hTangent hPrimitive
  have hLength' (a : Fin 6) :
      fA (r a) = e (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)) :=
    (hLength a).trans (hCoords a)
  let hA : CommRing A := OreLocalization.instCommRing (S := p.primeCompl)
  let hDomain := IsLocalization.isDomain_of_local_atPrime hp
  exact @reducedField_finite_tangent_adjacent_of_field_equiv times q _ _ i j _ A L hA hDomain
    hDvr kA _ _ hij e ho hc t₀ ht₀ hcenter hI D hD fA hf z hz m c hRegular hTangent hPositions
    r hLength' hZero hUnits a s hs hVar

end

end SaariVerification.NewtonianTrajectory
