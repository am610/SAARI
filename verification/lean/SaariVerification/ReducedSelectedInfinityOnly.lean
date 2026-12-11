import SaariVerification.ReducedSelectedPoleAlternatives
import SaariVerification.ReducedNormalizedFiniteTransverseFalse
import SaariVerification.NormalizedBoundaryScaling
import SaariVerification.ReducedNormalizedInfinityAdjacent

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped BigOperators

set_option synthInstance.maxHeartbeats 180000 in
/-- The projective distance data, adjacent zeros, and primitive derivation
at a selected infinite collision divisor. Four maximal poles force tangency. -/
def NormalizedInfiniteCollisionBoundary {K L : Type}
    [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L] [Algebra K L]
    (coords : Option (Fin 6) → K) (D : Derivation ℂ L L) : Prop :=
  ∃ j, coords j ≠ 0 ∧
    let R := projectiveChartRing ℂ coords j
    let C := integralClosure R L
    ∃ (p : Ideal C) (hp : p.IsPrime), letI := hp
      let A := Localization.AtPrime p
      IsDiscreteValuationRing A ∧ ringKrullDim (R ⧸ p.under R) = 1 ∧
      ∃ f : A →+* L, Function.Injective f ∧
        (∀ v : C, f (algebraMap C A v) = algebraMap _ L v) ∧
        ∃ a b : Fin 6, a ≠ b ∧
          ((fourPairs a).1 = (fourPairs b).1 ∨ (fourPairs a).1 = (fourPairs b).2 ∨
            (fourPairs a).2 = (fourPairs b).1 ∨ (fourPairs a).2 = (fourPairs b).2) ∧
          let F := IsLocalRing.ResidueField A
          letI : DecidableEq F := Classical.decEq F
          let x (v : Option (Fin 6)) := normalizedChartResidue coords j p
            (projectiveChartCoordinate coords j v)
          let S := Finset.univ.filter fun v : Fin 6 => x (some v) ≠ 0
          x none = 0 ∧ 3 ≤ S.card ∧ S.card ≤ 4 ∧
            (∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : A,
              f r = algebraMap K L (coords (some v)) ∧ IsLocalRing.residue A r = 0) ∧
            (S.card = 4 → S = Finset.univ \ ({a, b} : Finset (Fin 6))) ∧
            (S.card = 3 → ∃ c : Fin 4, ∀ v ∈ S, (fourPairs v).1 = c ∨ (fourPairs v).2 = c) ∧
            ∃ (z : A) (m : ℤ), Irreducible z ∧
              (∀ v : A, f z ^ m * D (f v) ∈ Set.range f) ∧
              (∃ v : A, ∃ u : Aˣ, f z ^ m * D (f v) = f (u : A)) ∧
              ((∃ c : A, f z ^ m * D (f z) = f (z * c)) ∨
                (S.card = 3 ∧ ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)))

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 310000 in
set_option maxRecDepth 4300 in
set_option maxHeartbeats 15000000 in
/-- With the isolated-triangle slope obstruction, a dimension-two
nonrigid trajectory must supply an infinite collision divisor. -/
theorem reducedField_exists_normalized_infinite_collision_of_fixedSlope
    (hFixed : ∀ mode, NonzeroFixedSlopeProfile ℂ mode)
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ringKrullDim q.DistanceCoordinateRing = 2) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    NormalizedInfiniteCollisionBoundary (L := L) q.signedProjectiveCoordinates
      (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij) := by
  intro K L
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  let coords := q.signedProjectiveCoordinates
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hBoundary := q.reducedField_exists_normalized_collision_alternative hij ho hc hcenter ht₀ hI hn hDim
  change NormalizedCollisionBoundary coords D at hBoundary
  rcases hBoundary with ⟨chart, hChart, p, hp, hDvr, hImage, f, hf, hfC, a, d, had, _, _, hAdj, hFinite | hInfinity⟩
  · letI : p.IsPrime := hp
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
    letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
    letI : IsDiscreteValuationRing A := hDvr
    obtain ⟨_, r, hr, hThree, z, hz, m, hReg, u, hTrans⟩ := hFinite
    exact (q.reducedField_normalized_finite_transverse_false_of_fixedSlope hFixed hij
      (AlgEquiv.refl : L ≃ₐ[ℂ] L) ho hc ht₀ hcenter hI hn coords rfl q.signedProjectiveCoordinates_generate
      (fun _ => rfl) D (fun _ => rfl) hChart p hImage f hf hfC z hz m u hReg hTrans r hr hThree).elim
  · letI : p.IsPrime := hp
    let R := projectiveChartRing ℂ coords chart
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
    letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
    letI : IsDiscreteValuationRing A := hDvr
    letI : DecidableEq (IsLocalRing.ResidueField A) := Classical.decEq _
    let x (v : Option (Fin 6)) := normalizedChartResidue coords chart p
      (projectiveChartCoordinate coords chart v)
    let S := Finset.univ.filter fun v : Fin 6 => x (some v) ≠ 0
    obtain ⟨hInf, hLo, hHi, hZeros, hFour, hStar⟩ := hInfinity
    have hNZ : D ≠ 0 := q.reducedPhaseFieldDerivation_ne_zero ho hc hcenter ht₀ hij hn
    obtain ⟨z, m, hz, hReg, hPrim, hScale⟩ := normalized_boundary_primitive_scaling coords
      rfl q.signedProjectiveCoordinates_generate hChart p f hfC D hNZ
    refine ⟨chart, hChart, p, hp, hDvr, hImage, f, hf, hfC, a, d, had, hAdj,
      hInf, hLo, hHi, hZeros, hFour, hStar, z, m, hz, hReg, hPrim, ?_⟩
    rcases hScale with hTangent | ⟨u, hu⟩
    · exact Or.inl hTangent
    · refine Or.inr ⟨?_, u, hu⟩
      change 3 ≤ S.card at hLo
      change S.card ≤ 4 at hHi
      change S.card = 3
      by_contra hNotThree
      have hCard : S.card = 4 := by omega
      have hS : S = Finset.univ \ ({a, d} : Finset (Fin 6)) := hFour hCard
      have hPoles (v : Fin 6) (hva : v ≠ a) (hvd : v ≠ d) : x (some v) ≠ 0 := by
        have hv : v ∈ S := by rw [hS]; simp [hva, hvd]
        exact (Finset.mem_filter.mp hv).2
      exact q.reducedField_normalized_infinite_adjacent_transverse_false hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
        ho hc ht₀ hcenter hI D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate
        (fun _ => rfl) hChart p f hfC hInf a d had hAdj hPoles hZeros z hz m u hReg hu

end

end SaariVerification.NewtonianTrajectory
