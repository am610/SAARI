import SaariVerification.ReducedSelectedInfinityOnly
import SaariVerification.FiniteTriangleFixedSlopeGoldenCertificate
import SaariVerification.FiniteTriangleFixedSlopeIndependentCertificate

namespace SaariVerification

/-- The fixed-slope resultant is nonzero on both noncubic profile families. -/
theorem TriangleCoefficient.fixedSlopeProfile_nonvanishing (K : Type*) [Field K] [CharZero K] :
    ∀ mode, NonzeroFixedSlopeProfile K mode
  | false => proportionalFixedSlopeNonvanishing K
  | true => independentFixedSlopeNonvanishing K

namespace NewtonianTrajectory

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 310000 in
set_option maxRecDepth 4300 in
set_option maxHeartbeats 15000000 in
/-- Every dimension-two nonrigid trajectory has a selected infinite collision
divisor. The modular resultants exclude the finite transverse branch.
At infinity, the four-pole configuration forces a tangent divisor. -/
theorem reducedField_exists_normalized_infinite_collision
    (hij : i ≠ j) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ringKrullDim q.DistanceCoordinateRing = 2) :
    let K := q.SignedDistanceField
    let L := q.ReducedPhaseFunctionField i j
    letI : Algebra K L := (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    NormalizedInfiniteCollisionBoundary (L := L) q.signedProjectiveCoordinates
      (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij) := by
  exact q.reducedField_exists_normalized_infinite_collision_of_fixedSlope
    (TriangleCoefficient.fixedSlopeProfile_nonvanishing ℂ) hij ho hc hcenter ht₀ hI hn hDim

end

end NewtonianTrajectory
end SaariVerification
