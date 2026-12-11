import SaariVerification.DimensionOnePairedPotentialFalse
import SaariVerification.DimensionThreeFalse

namespace SaariVerification

open scoped LaurentSeries PowerSeries

/-- The finite chart alternative that remains after the dimension-one
constant-potential branch and the higher dimensions are excluded. -/
def FiniteClosedChartObstruction : Prop :=
  ∀ {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times),
    IsOpen times → IsPreconnected times → q.IsCentered →
    ∀ {t₀ : ℝ}, t₀ ∈ times → (∀ t ∈ times, q.moment t = q.moment t₀) →
    ¬ q.IsRigidRotation → ringKrullDim q.DistanceCoordinateRing = 1 →
    ∀ (F : Type) [Field F] [CharZero F] [Algebra ℂ F] [DecidableEq F],
      ∀ (N : ℕ) (c : F⟦X⟧ˣ),
        let t : F⸨X⸩ := HahnSeries.single 1 1
        let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : F⟦X⟧) : F⸨X⸩))
          (0 : Derivation ℂ F F)
        ∀ S : FiniteLaurentNewtonianSystem ℂ F D
          (q.moment t₀ : ℂ) (-2 * Complex.I * (q.angular t₀ : ℂ)) (q.potential t₀ : ℂ),
          0 < N → 3 ≤ (Finset.univ.filter (fun e => PowerSeries.constantCoeff F (S.edge e) = 0)).card →
          False

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 8400000 in
/-- Excluding a finite closed chart with three zero lengths suffices
for planar Saari with four equal masses. -/
theorem planarFourBodySaari_of_finite_closed_chart
    (hFinite : FiniteClosedChartObstruction) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_dimension_one
  intro times q ho hc hcenter t₀ ht₀ hI hDim
  apply Classical.byContradiction
  intro hn
  have hTime : times.Nonempty := ⟨t₀, ht₀⟩
  letI : q.phaseIdeal.IsPrime := q.phaseIdeal_isPrime ho hc hTime
  letI : q.signedDistanceIdeal.IsPrime := q.signedDistanceIdeal_isPrime ho hc hTime
  have hij : (0 : Fin 4) ≠ 1 := by decide
  letI : (q.reducedPhaseIdeal 0 1).IsPrime := q.reducedPhaseIdeal_isPrime ho hc hTime hij
  rcases q.dimension_one_finite_triple_or_constant_complementaryPotentials hij ho hc hcenter ht₀ hI hn hDim with
    ⟨F, hF, hChar, hAlg, N, c, S, hN, hThree⟩ | ⟨C, hC, hConst⟩
  · letI : DecidableEq F := Classical.decEq F
    exact @hFinite times q ho hc hcenter t₀ ht₀ hI hn hDim F hF hChar hAlg _ N c S hN hThree
  · exact hn (q.dimension_one_rigid_of_paired_potentials hij ho hc hcenter ht₀ hI hDim C hC hConst)

end SaariVerification
