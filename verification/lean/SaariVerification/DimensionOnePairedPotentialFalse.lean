import SaariVerification.DimensionOneReduction
import SaariVerification.DimensionOnePairedInfinity
import SaariVerification.ReducedPairSumConic

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators LaurentSeries

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 14000000 in
/-- The constant-complementary-potential alternative cannot support
a nonrigid dimension-one distance curve. -/
theorem dimension_one_rigid_of_paired_potentials
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hDim : ringKrullDim q.DistanceCoordinateRing = 1)
    (C : Fin 3 → ℝ) (hC : ∀ e, 0 < C e)
    (hConst : ∀ e, q.complementaryPotential e = algebraMap ℂ q.SignedDistanceField (C e : ℂ)) :
    q.IsRigidRotation := by
  classical
  apply Classical.byContradiction
  intro hn
  let K := q.SignedDistanceField
  let L := q.ReducedPhaseFunctionField i j
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  let coords := q.signedProjectiveCoordinates
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun u => (g.commutes u).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  let total : K := ∑ e, q.signedLength e
  have htr := q.signedDistanceField_trdeg_toNat_eq_one hDim
  let E := (AlgEquiv.refl : L ≃ₐ[ℂ] L)
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  have hAtPole {u : K} (hu : u ∉ (algebraMap ℂ K).range) : HasPoleOnNormalizedChart ℂ L coords u :=
    exists_normalized_projective_discrete_pole (L := L) coords (e := none) rfl
      q.signedProjectiveCoordinates_generate hu
  have hUnequal : ∃ e, q.signedLength e ∉ (algebraMap ℂ K).range := by
    apply Classical.byContradiction
    intro he
    have hh : (⊤ : IntermediateField ℂ K) ≤ ⊥ := by
      rw [← q.signedLength_generates, IntermediateField.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      exact IntermediateField.mem_bot.mpr (not_not.mp (fun h => he ⟨e, h⟩))
    apply hn
    apply q.rigid_of_signedDistanceField_trdeg_zero ho hc hcenter ht₀
    apply trdeg_eq_zero_iff.mpr
    constructor
    intro u
    obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp (hh (IntermediateField.mem_top (x := u)))
    exact isAlgebraic_algebraMap z
  have hU (t : ℝ) (ht : t ∈ times) : q.potential t = q.potential t₀ :=
    (q.potential_of_constant_inertia ho hc ht₀ ht hI).1
  have hI₀ := q.signedLength_inertia hcenter hI
  have hU₀ := q.signedLength_inverse_sum ht₀ hU
  have hCommon : ∀ i, C i = C 0 := by
    obtain ⟨e, he⟩ := hUnequal
    obtain ⟨chart, hChart, p, hp, hp₀, hDvr, _, f, hfC, hPole⟩ := hAtPole he
    let B := integralClosure (projectiveChartRing ℂ coords chart) L
    let A := Localization.AtPrime p
    letI : p.IsPrime := hp
    letI : CommRing A := @OreLocalization.instCommRing B _ p.primeCompl _
    letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime B _ _ p hp
    letI : IsDiscreteValuationRing A := hDvr
    have hInf : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0 := by
      apply Classical.byContradiction
      intro hFinite
      obtain ⟨r, hr⟩ := normalized_finite_chart_affine_lifts coords rfl hChart p f hfC hFinite
      exact hPole ⟨r e, hr e⟩
    exact (q.normalized_paired_potential_sum_regular C hC hConst hij E ho hc ht₀ hcenter hI hn htr
      D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate (fun _ => rfl)
      ((4 * q.moment t₀ : ℝ) : ℂ) (q.potential t₀ : ℂ) hI₀ q.signedLength_gram hU₀
      hChart p hp₀ f hfC hInf).1
  have hGround : total ∈ (algebraMap ℂ K).range := by
    apply Classical.byContradiction
    intro hu
    obtain ⟨chart, hChart, p, hp, hp₀, hDvr, _, f, hfC, hPole⟩ := hAtPole hu
    let B := integralClosure (projectiveChartRing ℂ coords chart) L
    let A := Localization.AtPrime p
    letI : p.IsPrime := hp
    letI : CommRing A := @OreLocalization.instCommRing B _ p.primeCompl _
    letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime B _ _ p hp
    letI : IsDiscreteValuationRing A := hDvr
    by_cases hInf : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0
    · exact hPole (q.normalized_paired_potential_sum_regular C hC hConst hij E ho hc ht₀ hcenter hI hn htr
      D (fun _ => rfl) coords rfl q.signedProjectiveCoordinates_generate (fun _ => rfl)
      ((4 * q.moment t₀ : ℝ) : ℂ) (q.potential t₀ : ℂ) hI₀ q.signedLength_gram hU₀
        hChart p hp₀ f hfC hInf).2
    · obtain ⟨r, hr⟩ := normalized_finite_chart_affine_lifts coords rfl hChart p f hfC hInf
      apply hPole
      refine ⟨∑ e, r e, ?_⟩
      rw [map_sum]
      change (∑ e, f (r e)) = (algebraMap K L) (∑ e, q.signedLength e)
      rw [map_sum]
      exact Finset.sum_congr rfl (fun e _ => hr e)
  obtain ⟨d, hd⟩ := hGround
  let A := q.SignedDistanceCoordinateRing
  let f := IsScalarTower.toAlgHom ℂ A K
  let s := q.evalSignedCoordinateRing t₀ ht₀
  have hInjective : Function.Injective f := IsFractionRing.injective A K
  have hD : ∑ e, q.signedEdge e = algebraMap ℂ A d := by
    apply hInjective
    rw [map_sum, f.commutes]
    exact hd.symm
  have hReal : d = ((∑ e, q.fourDistance t₀ e : ℝ) : ℂ) := by
    have he := congrArg s hD
    rw [s.commutes] at he
    simpa only [map_sum, s, q.eval_signedEdge, Complex.ofReal_sum] using he.symm
  apply hn
  apply q.rigid_of_common_complementaryPotential ho hc hcenter ht₀ hI (C 0)
    (C 0 * ∑ e, q.fourDistance t₀ e) (hC 0)
  · intro j
    rw [hConst, hCommon]
  · change (algebraMap ℂ K) ↑(C 0) * total = _
    rw [← hd, hReal, Complex.ofReal_mul, map_mul]

end

end SaariVerification.NewtonianTrajectory
