import SaariVerification.RectangleZeroPGenericCoefficientReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

private def base : ℤ := 2 ^ 1090

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
set_option exponentiation.threshold 4096 in
private theorem integerReplay :
    genericSparseInertiaAtInteger (base ^ 11) base 6 =
      genericExpectedAtInteger genericSixthFactor pZeroGenericSixthRows (base ^ 11) base := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
set_option exponentiation.threshold 4096 in
theorem zeroPGenericSixth_identity :
    zeroPGenericScaledEvenRemainder 6 = genericExpected genericSixthFactor pZeroGenericSixthRows := by
  exact genericRemainder_eq_of_integer_replay 6 (by decide) genericSixthFactor pZeroGenericSixthRows
    (by decide) base (by decide) (by decide +kernel) integerReplay

end SaariVerification.NewtonianTrajectory.RectangleCertificate
