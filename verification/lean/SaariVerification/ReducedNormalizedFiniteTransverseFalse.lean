import SaariVerification.ReducedNormalizedFiniteTransverseChart
import SaariVerification.FiniteTransverseNoncubicExclusion

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 285000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15100000 in
/-- The normalized finite transverse branch is impossible given the
fixed-slope obstruction for both isolated-triangle profiles. -/
theorem reducedField_normalized_finite_transverse_false_of_fixedSlope_of_positive_image
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hFixed : ∀ mode, NonzeroFixedSlopeProfile ℂ mode)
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
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) : False := by
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : Algebra ℂ A := ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap ℂ R))).toAlgebra
  let F := IsLocalRing.ResidueField (Localization.AtPrime (polynomialResidueIdeal A))
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : DecidableEq F := Classical.decEq F
  obtain ⟨c, S, _, hVar, hZeros⟩ :=
    q.reducedField_normalized_finite_transverse_chart_of_positive_image hij e ho hc ht₀ hcenter hI hn
      coords hOne hGen hCoords D hD hChart p hImage f hf hfC z hz m u hReg hTrans r hLength hThree
  have hMoment : (q.moment t₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (q.moment_positive ht₀).ne'
  exact FiniteLaurentNewtonianSystem.finite_transverse_curve_false_of_fixedSlope (K := F) hFixed
    (m.toNat + 1) (Nat.succ_pos _) c _ _ _ hMoment S hVar hZeros


set_option synthInstance.maxHeartbeats 285000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 15100000 in
/-- The specialization to a normalized divisor with a curve as its image. -/
theorem reducedField_normalized_finite_transverse_false_of_fixedSlope
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hFixed : ∀ mode, NonzeroFixedSlopeProfile ℂ mode)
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
      3 ≤ (Finset.univ.filter (fun a => IsLocalRing.residue A (r a) = 0)).card) : False :=
  q.reducedField_normalized_finite_transverse_false_of_fixedSlope_of_positive_image hFixed hij e ho hc ht₀ hcenter hI hn
    coords hOne hGen hCoords D hD hChart p (by rw [hImage]; decide) f hf hfC
    z hz m u hReg hTrans r hLength hThree

end

end SaariVerification.NewtonianTrajectory
