import SaariVerification.RectangleCheckerboardCandidateBounds
import SaariVerification.RectangleCheckerboardEvaluationCriterion
import SaariVerification.RectangleCheckerboardExactSixth
import SaariVerification.RectangleCheckerboardExactEighth

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCertificates

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem sixthBase_sufficient : checkerboardInertiaBound 6 + 2 ^ 878 < ((2 : ℤ) ^ 928).natAbs := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem eighthBase_sufficient : checkerboardInertiaBound 8 + 2 ^ 1222 < ((2 : ℤ) ^ 1280).natAbs := by
  decide +kernel

theorem checkerboardSixth_remainder_identity : integerCheckerboardRemainder 6 =
    checkerboardEmbed (checkerboardSixthFactor * polynomialOfCoefficients checkerboardSixthCoefficients) := by
  apply integerCheckerboardRemainder_eq_of_eval 6 (2 ^ 928) _ (by positivity)
  · exact (Nat.add_le_add_left checkerboardExpectedSixth_size _).trans_lt sixthBase_sufficient
  · rw [checkerboardExpectedSixth_eval]
    exact checkerboardSixth_integerReplay

theorem checkerboardEighth_remainder_identity : integerCheckerboardRemainder 8 =
    checkerboardEmbed (checkerboardEighthFactor * polynomialOfCoefficients checkerboardEighthCoefficients) := by
  apply integerCheckerboardRemainder_eq_of_eval 8 (2 ^ 1280) _ (by positivity)
  · exact (Nat.add_le_add_left checkerboardExpectedEighth_size _).trans_lt eighthBase_sufficient
  · rw [checkerboardExpectedEighth_eval]
    exact checkerboardEighth_integerReplay

/-- A physical nonsquare rectangle cannot pass the inertia tests
with both linear velocity modes zero. -/
theorem rationalRectangle_checkerboard_false (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) (P Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False :=
  checkerboard_exclusion_of_remainder_identities checkerboardSixth_remainder_identity
    checkerboardEighth_remainder_identity t ht ht₁ hSquare P Q hTests

end SaariVerification.NewtonianTrajectory.RectangleCertificate
