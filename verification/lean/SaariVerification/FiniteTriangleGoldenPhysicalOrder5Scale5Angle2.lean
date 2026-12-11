import SaariVerification.FiniteTriangleGoldenBoundedSlope

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

open NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem order5_scale5_angle2 : PhysicalJetGrid.ExactCell false 3 4 2 := by
  apply transfer
  apply PowerDenominatorFraction.eq_of_aligned
  apply SquareExtension.ext
  all_goals
    apply BoundedSlopePolynomial.eq_of_sample (base := radix) (by decide +kernel)
    · decide +kernel
    · decide +kernel

end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
