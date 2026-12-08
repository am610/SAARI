import SaariVerification.DimensionThreeReduction
import SaariVerification.SaariRemainingDimensions
import SaariVerification.RectangleZeroPExactElimination
import SaariVerification.RectangleZeroPGenericSixthIdentity
import SaariVerification.RectangleZeroPGenericEighthIdentity
import SaariVerification.RectangleZeroPGenericTenthIdentity
import SaariVerification.RectangleZeroPCriticalWitness.Norm

namespace SaariVerification.NewtonianTrajectory

namespace RectangleCertificate

/-- The last rectangle branch has no common zero of the Taylor tests. -/
theorem rationalRectangle_zeroP_nonzeroB_false
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (htSq : t ^ 2 + 2 * t - 1 ≠ 0)
    (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  have hCritical := zeroP_critical_of_generic_replays zeroPGenericSixth_identity zeroPGenericEighth_identity
    zeroPGenericTenth_identity t ht ht₁ htSq B C₀ Q hB hTests
  exact ZeroPCriticalFactor2Norm.critical_false t ht ht₁ B C₀ Q hB hCritical hTests

end RectangleCertificate

/-- A nonrigid constant-inertia planar four-body orbit has distance
dimension strictly below three. -/
theorem reducedField_distance_dimension_three_false {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hMoment : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬ q.IsRigidRotation)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing) : False :=
  dimension_three_false_of_zeroMode q ho hc hcenter ht₀ hMoment hNonrigid hDim
    RectangleCertificate.rationalRectangle_zeroP_nonzeroB_false

end SaariVerification.NewtonianTrajectory

namespace SaariVerification

/-- Once the remaining dimension-one exclusion is proved, the
equal-mass planar Saari statement follows. -/
theorem planarFourBodySaari_of_dimension_one
    (hOne : ∀ {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times),
      IsOpen times → IsPreconnected times → q.IsCentered →
      ∀ {t₀ : ℝ}, t₀ ∈ times → (∀ t ∈ times, q.moment t = q.moment t₀) →
      ringKrullDim q.DistanceCoordinateRing = 1 → q.IsRigidRotation) : PlanarFourBodySaari := by
  classical
  apply planarFourBodySaari_of_dimension_one_three hOne
  intro times q ho hc hcenter t₀ ht₀ hMoment hDim
  by_contra hNonrigid
  exact q.reducedField_distance_dimension_three_false ho hc hcenter ht₀ hMoment hNonrigid hDim.ge

end SaariVerification
