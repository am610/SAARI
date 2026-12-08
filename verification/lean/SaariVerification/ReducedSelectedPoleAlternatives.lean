import SaariVerification.ReducedSelectedFinitePole
import SaariVerification.ReducedSelectedInfinitePole
import SaariVerification.ProjectiveInfinityStar

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

/-- The normalized boundary data supplied by a complementary potential pole. -/
def NormalizedCollisionBoundary {K L : Type}
    [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L] [Algebra K L]
    (coords : Option (Fin 6) → K) (D : Derivation ℂ L L) : Prop :=
    ∃ j, coords j ≠ 0 ∧
      let R := projectiveChartRing ℂ coords j
      let C := integralClosure R L
      ∃ (p : Ideal C) (hp : p.IsPrime), letI := hp
        let A := Localization.AtPrime p
        IsDiscreteValuationRing A ∧ ringKrullDim (R ⧸ p.under R) = 1 ∧
        ∃ f : A →+* L, Function.Injective f ∧
          (∀ a : C, f (algebraMap C A a) = algebraMap C L a) ∧
          ∃ a b : Fin 6, a ≠ b ∧
            (algebraMap K L (coords (some a)))⁻¹ ∉ Set.range f ∧
            (algebraMap K L (coords (some b)))⁻¹ ∉ Set.range f ∧
            ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
              (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) ∧
            let F := IsLocalRing.ResidueField A
            letI : DecidableEq F := Classical.decEq F
            let x (e : Option (Fin 6)) := normalizedChartResidue coords j p
              (projectiveChartCoordinate coords j e)
            let S := Finset.univ.filter fun e : Fin 6 => x (some e) ≠ 0
            (x none ≠ 0 ∧ ∃ r : Fin 6 → A, (∀ e, f (r e) = algebraMap K L (coords (some e))) ∧
              3 ≤ (Finset.univ.filter (fun e => IsLocalRing.residue A (r e) = 0)).card ∧
              ∃ z : A, Irreducible z ∧ ∃ m : ℤ, (∀ e, f z ^ m * D (f e) ∈ Set.range f) ∧
                ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) ∨
            (x none = 0 ∧ 3 ≤ S.card ∧ S.card ≤ 4 ∧
              (∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : A,
                f r = algebraMap K L (coords (some v)) ∧ IsLocalRing.residue A r = 0) ∧
              (S.card = 4 → S = Finset.univ \ ({a, b} : Finset (Fin 6))) ∧
              (S.card = 3 → ∃ c : Fin 4, ∀ e ∈ S, (fourPairs e).1 = c ∨ (fourPairs e).2 = c))

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 10000000 in
/-- A nonrigid orbit of dimension two supplies a normalized collision
divisor. A finite divisor is transverse with at least three zero lengths.
At infinity the maximal poles form a star or omit the two adjacent zeros. -/
theorem reducedField_exists_normalized_collision_alternative
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ringKrullDim q.DistanceCoordinateRing = 2) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    NormalizedCollisionBoundary q.signedProjectiveCoordinates
      (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij) := by
  intro K L
  let coords := q.signedProjectiveCoordinates
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  obtain ⟨s, j', hj', p, hp, -, hDvr, hImage, f, hfC, hPole⟩ :=
    q.exists_complementaryPotential_pole_over_curve hij ho hc hcenter ht₀ hI hDim
  letI : p.IsPrime := hp
  let R := projectiveChartRing ℂ coords j'
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  let hDomain := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDomain A := hDomain
  letI : IsDiscreteValuationRing A := hDvr
  have hOne : coords none = 1 := rfl
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hj' q.signedProjectiveCoordinates_generate
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A L := f.toAlgebra
  let hFraction := @fractionField_of_prime_localization C L _ _ _ _ _ p hp f hfC
  letI : IsFractionRing A L := hFraction
  have hf : Function.Injective f := IsFractionRing.injective A L
  have hU : ∀ t ∈ times, q.potential t = q.potential t₀ :=
    fun t ht => (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  obtain ⟨a, d, had, ha, hd, hAdj⟩ := q.normalized_complementary_potential_pole_edges ht₀ hU p f hfC s hPole
  unfold NormalizedCollisionBoundary
  refine ⟨j', hj', p, hp, hDvr, hImage, f, hf, hfC, a, d, had, ha, hd, hAdj, ?_⟩
  by_cases hInfinite : normalizedChartResidue coords j' p (projectiveChartCoordinate coords j' none) = 0
  · obtain ⟨hLo, hHi, hZeros, hFour⟩ := normalized_infinite_support_of_adjacent_poles coords hOne
      q.signedProjectiveCoordinates_generate ((4 * q.moment t₀ : ℝ) : ℂ)
      (q.signedLength_inertia hcenter hI) hj' p hImage f hf hfC hInfinite a d had ha hd
    exact Or.inr ⟨hInfinite, hLo, hHi, hZeros, hFour,
      normalized_infinite_three_poles_are_star coords hOne ((4 * q.moment t₀ : ℝ) : ℂ)
        (q.signedLength_inertia hcenter hI) q.signedLength_gram hj' p hInfinite⟩
  · exact Or.inl ⟨hInfinite, q.reducedField_normalized_selected_finite_transverse hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
      ho hc ht₀ hcenter hI hn D (fun _ => rfl) coords hOne q.signedProjectiveCoordinates_generate
      (fun _ => rfl) hj' p hImage f hf hfC a d had ha hd hAdj hInfinite⟩

end

end SaariVerification.NewtonianTrajectory
