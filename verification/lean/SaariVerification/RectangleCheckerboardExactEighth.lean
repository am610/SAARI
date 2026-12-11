import SaariVerification.RectangleCheckerboardIntegerEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 2048 in
/-- The order-eight integer replay agrees with the stored certificate at its evaluation base. -/
theorem checkerboardEighth_integerReplay : checkerboardRemainderAtInteger (2 ^ 1280) 8 =
    SquareExtension.C (SquareExtension.C (checkerboardExpectedEighthAt (2 ^ 1280))) := by
  decide +kernel

end SaariVerification.NewtonianTrajectory.RectangleCertificate
