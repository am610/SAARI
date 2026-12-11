import SaariVerification.RectangleMixedEvaluationCriterion

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCertificates

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem mixedEighthBase_sufficient : mixedInertiaBound 8 + 2 ^ 1440 < 2 ^ 1477 := by
  decide +kernel

theorem mixedEighth_remainder_identity_of_exact (t : ℤ) (ht : t ≠ 0) (hBase : 2 ^ 1477 ≤ t.natAbs)
    (h :
      (threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)
        (mixedVelocityDenominatorAt t) t 8).constant.constant.constant = mixedExpectedEighthAt t) :
    (integerMixedRemainder 8).constant.constant.constant =
      mixedEighthFactor * polynomialOfCoefficients mixedRemainderRightCoefficients := by
  apply integerMixedRemainder_constant_eq_of_eval 8 t ht
  · exact ((Nat.add_le_add_left mixedExpectedEighth_size _).trans_lt mixedEighthBase_sufficient).trans_le hBase
  · rw [mixedExpectedEighth_eval]
    exact h

end SaariVerification.NewtonianTrajectory.RectangleCertificate
