import SaariVerification.RectangleZeroPGenericWitness.Order8

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

/-- The order-eight coefficient agrees with its factored integer numerator. -/
theorem zeroPGenericEighth_identity :
    zeroPGenericScaledEvenRemainder 8 = genericExpected genericEighthFactor pZeroGenericEighthRows :=
  GenericIntegerWitness.zeroPGenericEighth_identity

end SaariVerification.NewtonianTrajectory.RectangleCertificate
