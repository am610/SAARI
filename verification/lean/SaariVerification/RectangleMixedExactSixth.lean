import SaariVerification.RectangleMixedRemainderValues
import SaariVerification.RectangleThreeSquareRecurrence

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
set_option exponentiation.threshold 2048 in
theorem mixedSixth_integerReplay :
    let t : ℤ := 2 ^ 1088
    threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t) (mixedVelocityDenominatorAt t) t 6 =
      threeSquareEmbed _ _ _ (mixedExpectedSixthAt t) := by
  decide +kernel

end SaariVerification.NewtonianTrajectory.RectangleCertificate
