import SaariVerification.RectangleZeroPGenericWitness.Order10

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

/-- The order-ten coefficient agrees with its factored integer numerator. -/
theorem zeroPGenericTenth_identity :
    zeroPGenericScaledEvenRemainder 10 = genericExpected genericTenthFactor pZeroGenericTenthRows :=
  GenericIntegerWitness.zeroPGenericTenth_identity

end SaariVerification.NewtonianTrajectory.RectangleCertificate
