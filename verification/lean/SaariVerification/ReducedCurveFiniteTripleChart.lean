import SaariVerification.ReducedCurveFiniteTriple
import SaariVerification.ReducedCurveFiniteLaurentChart

namespace SaariVerification.NewtonianTrajectory

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 265000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 13000000 in
/-- A nonconstant complementary partial potential gives an exact finite
inertial Laurent system with at least three zero edge residues. -/
theorem reducedField_curve_finite_triple_inertial_chart
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (hn : ¬ q.IsRigidRotation) (hDim : ((Algebra.trdeg ℂ q.SignedDistanceField).toNat : WithBot ℕ∞) = 1)
    (s : Fin 3) (hNC : q.complementaryPotential s ∉ (algebraMap ℂ q.SignedDistanceField).range) :
    ∃ (F : Type) (hField : Field F),
    letI : Field F := hField
    ∃ (_hChar : CharZero F) (hAlg : Algebra ℂ F),
    letI : Algebra ℂ F := hAlg
    letI : DecidableEq F := Classical.decEq _
    let t : F⸨X⸩ := HahnSeries.single 1 1
    ∃ (N : ℕ) (c : F⟦X⟧ˣ)
      (S : FiniteLaurentNewtonianSystem ℂ F
        (scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩)) (0 : Derivation ℂ F F))
        (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ)),
      0 < N ∧ 3 ≤ (Finset.univ.filter (fun a => PowerSeries.constantCoeff F (S.edge a) = 0)).card := by
  let K := q.SignedDistanceField
  let L := q.ReducedPhaseFunctionField i j
  let coords := q.signedProjectiveCoordinates
  let g := q.signedDistanceFieldToReducedPhaseFunctionField hij
  letI : Algebra K L := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  letI : FiniteDimensional K L := q.reducedPhaseFunctionField_finite_over_signedDistances
    ho hc hcenter hij ht₀ hI
  obtain ⟨chart, hChart, p, hp, hp₀, hDvr, f, _, hfC, hFinite, a, b, d, hab, had, hbd, ha, hb, hd⟩ :=
    q.reducedField_curve_has_finite_triple_of_nonconstant_partialPotential hij ho hc hcenter ht₀ hI hn hDim s hNC
  letI : p.IsPrime := hp
  let R := projectiveChartRing ℂ coords chart
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : CommRing A := @OreLocalization.instCommRing C _ p.primeCompl _
  letI : IsDomain A := @IsLocalization.isDomain_of_local_atPrime C _ _ p hp
  letI : IsDiscreteValuationRing A := hDvr
  let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
  obtain ⟨F, hField, hChar, hAlg, N, c, S, hN, hZero⟩ :=
    q.reducedField_normalized_curve_finite_inertial_chart hij (AlgEquiv.refl : L ≃ₐ[ℂ] L)
      ho hc ht₀ hcenter hI hn coords rfl q.signedProjectiveCoordinates_generate (fun _ => rfl)
      hDim D (fun _ => rfl) hChart p f hfC hp₀ hFinite
  letI : DecidableEq F := Classical.decEq _
  refine ⟨F, hField, hChar, hAlg, N, c, S, hN, ?_⟩
  have hSub : ({a, b, d} : Finset (Fin 6)) ⊆
      Finset.univ.filter (fun e => PowerSeries.constantCoeff F (S.edge e) = 0) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with rfl | rfl | rfl
    · exact hZero _ ha
    · exact hZero _ hb
    · exact hZero _ hd
  simpa [hab, had, hbd] using Finset.card_le_card hSub

end

end SaariVerification.NewtonianTrajectory
