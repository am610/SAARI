import SaariVerification.RectangleTwoSquareCriterion
import SaariVerification.RectangleZeroPZeroBBounds
import SaariVerification.RectangleZeroPZeroBExactSixth
import SaariVerification.RectangleZeroPZeroBExactEighth

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCertificates

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem zeroPZeroBSixthBase_sufficient : twoSquareInertiaBound (2 ^ 16) (2 ^ 19) (2 ^ 22) 6 + 2 ^ 909 <
    ((2 : ℤ) ^ 952).natAbs := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem zeroPZeroBEighthBase_sufficient : twoSquareInertiaBound (2 ^ 16) (2 ^ 19) (2 ^ 22) 8 + 2 ^ 1264 <
    ((2 : ℤ) ^ 1328).natAbs := by decide +kernel

theorem zeroPZeroBSixth_remainder_identity :
    integerTwoSquareRemainder zeroPZeroBScaledCSquare zeroPZeroBScaledQSquare zeroPZeroBVelocityDenominator 1 3 6 =
      twoSquareEmbed _ _ (zeroPZeroBSixthFactor * polynomialOfCoefficients zeroPZeroBLeftCoefficients) := by
  let t : ℤ := 2 ^ 952
  refine integerTwoSquareRemainder_eq_of_eval _ _ _ (2 ^ 16) (2 ^ 19) (2 ^ 22) (by decide) (by decide)
    zeroPZeroBCSquare_size zeroPZeroBQSquare_size zeroPZeroBVelocityDenominator_size 1 3 6 t
    (by dsimp only [t]; positivity) _ ?_ _ _ _ (zeroPZeroBCSquare_eval t) (zeroPZeroBQSquare_eval t)
    (zeroPZeroBVelocityDenominator_eval t) ?_
  · exact (Nat.add_le_add_left zeroPZeroBExpectedSixth_size _).trans_lt zeroPZeroBSixthBase_sufficient
  · rw [zeroPZeroBExpectedSixth_eval]
    exact zeroPZeroBSixth_integerReplay

theorem zeroPZeroBEighth_remainder_identity :
    integerTwoSquareRemainder zeroPZeroBScaledCSquare zeroPZeroBScaledQSquare zeroPZeroBVelocityDenominator 1 3 8 =
      twoSquareEmbed _ _ (zeroPZeroBEighthFactor * polynomialOfCoefficients zeroPZeroBRightCoefficients) := by
  let t : ℤ := 2 ^ 1328
  refine integerTwoSquareRemainder_eq_of_eval _ _ _ (2 ^ 16) (2 ^ 19) (2 ^ 22) (by decide) (by decide)
    zeroPZeroBCSquare_size zeroPZeroBQSquare_size zeroPZeroBVelocityDenominator_size 1 3 8 t
    (by dsimp only [t]; positivity) _ ?_ _ _ _ (zeroPZeroBCSquare_eval t) (zeroPZeroBQSquare_eval t)
    (zeroPZeroBVelocityDenominator_eval t) ?_
  · exact (Nat.add_le_add_left zeroPZeroBExpectedEighth_size _).trans_lt zeroPZeroBEighthBase_sufficient
  · rw [zeroPZeroBExpectedEighth_eval]
    exact zeroPZeroBEighth_integerReplay

/-- In the `P = 0` case, the remaining velocities cannot pass the
rectangle inertia tests if the linear mode `B` also vanishes. -/
theorem rationalRectangle_zeroP_zeroB_false (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (C Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![0, C, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False :=
  zeroPZeroB_exclusion_of_remainder_identities zeroPZeroBSixth_remainder_identity
    zeroPZeroBEighth_remainder_identity t ht ht₁ C Q hTests

end SaariVerification.NewtonianTrajectory.RectangleCertificate
