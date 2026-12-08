import SaariVerification.RectangleMixedCoefficientBounds
import SaariVerification.RectangleThreeSquareEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem integerMixedRemainder_constant_eval (n : ℕ) (t : ℤ) :
    ((integerMixedRemainder n).constant.constant.constant).eval t =
      (threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)
        (mixedVelocityDenominatorAt t) t n).constant.constant.constant := by
  have h := threeSquareRemainder_integerEvaluation mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare
      mixedVelocityDenominator t _ _ _ _ (mixedBSquare_eval t) (mixedPSquare_eval t) (mixedQSquare_eval t)
      (mixedVelocityDenominator_eval t) n
  let E := ThreeSquareRing (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)
  exact congrArg (fun x : E => x.constant.constant.constant) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
/-- An exact integer evaluation at a sufficiently large base identifies
the constant polynomial coefficient of a mixed remainder. -/
theorem integerMixedRemainder_constant_eq_of_eval (n : ℕ) (t : ℤ) (ht : t ≠ 0) (s : ℤ[X])
    (hb : mixedInertiaBound n + coefficientAbsSum s < t.natAbs)
    (he : (threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)
      (mixedVelocityDenominatorAt t) t n).constant.constant.constant = s.eval t) :
    (integerMixedRemainder n).constant.constant.constant = s := by
  apply intPolynomial_eq_of_absSum_eval ht
  · exact (Nat.add_le_add_right (integerMixedRemainder_constant_bound n) _).trans_lt hb
  · exact (integerMixedRemainder_constant_eval n t).trans he

end SaariVerification.NewtonianTrajectory.RectangleCertificate
