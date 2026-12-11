import SaariVerification.RectangleCheckerboardIntegerEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 2048 in
/-- The order-six integer replay agrees with the stored certificate at its evaluation base. -/
theorem checkerboardSixth_integerReplay : checkerboardRemainderAtInteger (2 ^ 928) 6 =
    SquareExtension.C (SquareExtension.C (checkerboardExpectedSixthAt (2 ^ 928))) := by
  decide +kernel

end SaariVerification.NewtonianTrajectory.RectangleCertificate
