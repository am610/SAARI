import SaariVerification.RectangleZeroPGenericWitness.Row8
import SaariVerification.RectangleZeroPGenericWitness.Position9

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem integerReplay10 :
    genericSparseInertiaAtInteger u base 10 = genericExpectedAtInteger genericTenthFactor pZeroGenericTenthRows u base := by
  change (computeClearedInertia D x v c 10).constant.constant = _
  rw [@computeClearedInertia_of_lastRow A _ D x v c 8 T8 P10 table8 nextPosition9]
  decide +kernel

theorem zeroPGenericTenth_identity :
    zeroPGenericScaledEvenRemainder 10 = genericExpected genericTenthFactor pZeroGenericTenthRows := by
  exact genericRemainder_eq_of_integer_replay 10 (by decide) genericTenthFactor pZeroGenericTenthRows
    (by decide) base (by decide) (by decide +kernel) integerReplay10

#print axioms zeroPGenericTenth_identity

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
