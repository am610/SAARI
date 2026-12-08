import SaariVerification.ReducedCurvePartialPotentials
import SaariVerification.ReducedCurveInfinityZero

namespace SaariVerification.NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 265000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 13000000 in
/-- A nonconstant complementary partial potential on a nonrigid distance
curve yields a normalized finite place with at least three vanishing signed lengths. -/
theorem reducedField_curve_has_finite_triple_of_nonconstant_partialPotential
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (hDim : ((Algebra.trdeg ℂ q.SignedDistanceField).toNat : WithBot ℕ∞) = 1)
    (s : Fin 3) (hNC : q.complementaryPotential s ∉ (algebraMap ℂ q.SignedDistanceField).range) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    let coords := q.signedProjectiveCoordinates
    ∃ chart, coords chart ≠ 0 ∧
      let R := projectiveChartRing ℂ coords chart
      let C := integralClosure R L
      ∃ (p : Ideal C) (hp : p.IsPrime), letI : p.IsPrime := hp
        let A := Localization.AtPrime p
        letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
        letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
        p ≠ ⊥ ∧ IsDiscreteValuationRing A ∧
        ∃ f : A →+* L, Function.Injective f ∧
          (∀ a : C, f (algebraMap C A a) = algebraMap C L a) ∧
          normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) ≠ 0 ∧
          ∃ a b d : Fin 6, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
            (algebraMap K L (q.signedLength a))⁻¹ ∉ Set.range f ∧
            (algebraMap K L (q.signedLength b))⁻¹ ∉ Set.range f ∧
            (algebraMap K L (q.signedLength d))⁻¹ ∉ Set.range f := by
  apply q.reducedField_curve_finite_triple_of_nonconstant_partialPotential hij ho hc hcenter ht₀ hI hn hDim s hNC
  dsimp only
  intro chart hChart p hp hp₀ hDvr f _ hfC hInf e
  let K := q.SignedDistanceField
  let L := q.ReducedPhaseFunctionField i j
  let coords := q.signedProjectiveCoordinates
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  letI : p.IsPrime := hp
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  by_contra he
  exact q.reducedField_normalized_curve_infinite_zero_false hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
    ho hc ht₀ hcenter hI hn hDim D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate (fun _ => rfl)
    ((4 * q.moment t₀ : ℝ) : ℂ) (q.potential t₀ : ℂ) (q.signedLength_inertia hcenter hI)
    q.signedLength_gram (q.signedLength_inverse_sum ht₀ hU) hChart p hp₀ f hfC hInf ⟨e, he⟩

end

end SaariVerification.NewtonianTrajectory
