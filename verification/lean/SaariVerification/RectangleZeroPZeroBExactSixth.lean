import SaariVerification.RectangleZeroPZeroBRemainders

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 2048 in
theorem zeroPZeroBSixth_integerReplay :
    let t : ℤ := 2 ^ 952
    twoSquareRemainderAtInteger (zeroPZeroBCSquareAt t) (zeroPZeroBQSquareAt t) (zeroPZeroBVelocityDenominatorAt t) t 1 3 6 =
      twoSquareEmbed _ _ (zeroPZeroBExpectedSixthAt t) := by
  decide +kernel

end SaariVerification.NewtonianTrajectory.RectangleCertificate
