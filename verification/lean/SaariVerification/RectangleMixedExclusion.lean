import SaariVerification.RectangleMixedEighthCriterion
import SaariVerification.RectangleMixedEighthWitness.Result
import SaariVerification.RectangleMixedRemainders
import SaariVerification.RectangleMixedSixthIdentity

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCertificates

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

private theorem mixedEighthBase_ne_zero : RectangleMixedEighthWitness.t ≠ 0 := by
  decide +kernel

private theorem mixedEighthBase_large : 2 ^ 1477 ≤ RectangleMixedEighthWitness.t.natAbs := by
  decide +kernel

theorem mixedEighth_remainder_identity :
    (integerMixedRemainder 8).constant.constant.constant =
      mixedEighthFactor * polynomialOfCoefficients mixedRemainderRightCoefficients :=
  mixedEighth_remainder_identity_of_exact RectangleMixedEighthWitness.t mixedEighthBase_ne_zero mixedEighthBase_large
    RectangleMixedEighthWitness.integerReplay

/-- At a physical nonsquare rectangle the mixed case with all of
`B`, `P` and `Q` nonzero cannot satisfy the inertia tests. -/
theorem rationalRectangle_mixed_false (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hs : t ^ 2 + 2 * t - 1 ≠ 0) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False :=
  mixed_exclusion_of_remainder_identities mixedSixth_remainder_identity mixedEighth_remainder_identity t ht ht₁ hs B C₀ P Q hB hP hQ hTests

end SaariVerification.NewtonianTrajectory.RectangleCertificate
