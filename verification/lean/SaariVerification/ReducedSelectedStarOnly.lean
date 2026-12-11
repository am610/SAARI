import SaariVerification.ReducedCertifiedFiniteBoundaryExclusion
import SaariVerification.ReducedNormalizedInfinityAdjacentTangent

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 185000 in
/-- The selected infinite collision is a star of three maximal poles,
with the primitive derivation retained on its normalized local ring. -/
def NormalizedInfiniteStarCollisionBoundary {K L : Type}
    [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L] [Algebra K L]
    (coords : Option (Fin 6) → K) (D : Derivation ℂ L L) : Prop :=
  ∃ j, coords j ≠ 0 ∧
    let R := projectiveChartRing ℂ coords j
    let C := integralClosure R L
    ∃ (p : Ideal C) (hp : p.IsPrime), letI := hp
      let A := Localization.AtPrime p
      IsDiscreteValuationRing A ∧ ringKrullDim (R ⧸ p.under R) = 1 ∧
      ∃ f : A →+* L, Function.Injective f ∧
        (∀ v : C, f (algebraMap C A v) = algebraMap C L v) ∧
        ∃ a b : Fin 6, a ≠ b ∧
          let F := IsLocalRing.ResidueField A
          letI : DecidableEq F := Classical.decEq F
          let x (v : Option (Fin 6)) := normalizedChartResidue coords j p
            (projectiveChartCoordinate coords j v)
          let S := Finset.univ.filter fun v : Fin 6 => x (some v) ≠ 0
          x none = 0 ∧ S.card = 3 ∧
            (∃ c : Fin 4, ∀ v ∈ S, (fourPairs v).1 = c ∨ (fourPairs v).2 = c) ∧
            (∀ v ∈ ({a, b} : Finset (Fin 6)), ∃ r : A,
              f r = algebraMap K L (coords (some v)) ∧ IsLocalRing.residue A r = 0) ∧
            ∃ (z : A) (m : ℤ), Irreducible z ∧
              (∀ v : A, f z ^ m * D (f v) ∈ f.range) ∧
              (∃ v : A, ∃ u : Aˣ, f z ^ m * D (f v) = f (u : A)) ∧
              ((∃ c : A, f z ^ m * D (f z) = f (z * c)) ∨
                ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A))

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 295000 in
set_option maxRecDepth 4550 in
set_option maxHeartbeats 13000000 in
/-- Both four-pole branches and the finite collision branch are
excluded, so a dimension-two nonrigid orbit must supply a star divisor. -/
theorem reducedField_exists_normalized_infinite_star_collision
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ringKrullDim q.DistanceCoordinateRing = 2) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    NormalizedInfiniteStarCollisionBoundary (L := L) q.signedProjectiveCoordinates
      (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij) := by
  intro K L
  let b := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  let coords := q.signedProjectiveCoordinates
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  obtain ⟨chart, hChart, p, hp, hDvr, hImage, f, hf, hfC, a, d, had, hAdj,
    hInf, hLo, hHi, hZeros, hFour, hStar, z, m, hz, hReg, hPrim, hScale⟩ :=
    q.reducedField_exists_normalized_infinite_collision hij ho hc hcenter ht₀ hI hn hDim
  letI : p.IsPrime := hp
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
  have hThree : S.card = 3 := by
    by_cases hThree : S.card = 3
    · exact hThree
    exfalso
    change 3 ≤ S.card at hLo
    change S.card ≤ 4 at hHi
    have hCard : S.card = 4 := by omega
    have hS : S = Finset.univ \ ({a, d} : Finset (Fin 6)) := hFour hCard
    have hPoles (v : Fin 6) (hva : v ≠ a) (hvd : v ≠ d) : x (some v) ≠ 0 := by
      have he : v ∈ S := by rw [hS]; simp [hva, hvd]
      exact (Finset.mem_filter.mp he).2
    rcases hScale with ⟨c, hTan⟩ | ⟨hCard', _, _⟩
    · exact q.reducedField_normalized_infinite_adjacent_tangent_false hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
        ho hc ht₀ hcenter hI D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate
        (fun _ => rfl) hChart p f hfC hImage hInf a d had hAdj hPoles hZeros z hz m c hReg hPrim hTan
    · exact hThree hCard'
  refine ⟨chart, hChart, p, hp, hDvr, hImage, f, hf, hfC, a, d, had, hInf, hThree,
    hStar hThree, hZeros, z, m, hz, hReg, hPrim, hScale.imp id (fun h => h.2)⟩

end

end SaariVerification.NewtonianTrajectory
