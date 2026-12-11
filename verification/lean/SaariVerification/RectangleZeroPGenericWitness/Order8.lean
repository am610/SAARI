import SaariVerification.RectangleZeroPGenericWitness.Row6
import SaariVerification.RectangleZeroPGenericWitness.Position7

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem replay :
    genericSparseInertiaAtInteger u base 8 = genericExpectedAtInteger genericEighthFactor pZeroGenericEighthRows u base := by
  change (computeClearedInertia D x v c 8).constant.constant = _
  rw [@computeClearedInertia_of_lastRow A _ D x v c 6 T6 P8 table6 nextPosition7]
  decide +kernel

theorem zeroPGenericEighth_identity :
    zeroPGenericScaledEvenRemainder 8 = genericExpected genericEighthFactor pZeroGenericEighthRows := by
  exact genericRemainder_eq_of_integer_replay 8 (by decide) genericEighthFactor pZeroGenericEighthRows
    (by decide) base (by decide) (by decide +kernel) replay

#print axioms zeroPGenericEighth_identity

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
