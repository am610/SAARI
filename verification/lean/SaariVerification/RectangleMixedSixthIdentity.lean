import SaariVerification.RectangleMixedEvaluationCriterion
import SaariVerification.RectangleMixedExactSixth

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCertificates

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem mixedSixthBase_sufficient : mixedInertiaBound 6 + 2 ^ 1040 < ((2 : ℤ) ^ 1088).natAbs := by
  decide +kernel

theorem mixedSixth_remainder_identity :
    (integerMixedRemainder 6).constant.constant.constant =
      mixedSixthFactor * polynomialOfCoefficients mixedRemainderLeftCoefficients := by
  apply integerMixedRemainder_constant_eq_of_eval 6 (2 ^ 1088) (by positivity)
  · exact (Nat.add_le_add_left mixedExpectedSixth_size _).trans_lt mixedSixthBase_sufficient
  · rw [mixedExpectedSixth_eval]
    exact congrArg (fun z => z.constant.constant.constant) mixedSixth_integerReplay

end SaariVerification.NewtonianTrajectory.RectangleCertificate
