import SaariVerification.FiniteTriangleGoldenBoundedSlope

namespace SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid

open NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem order3_scale5_angle4 : PhysicalJetGrid.ExactCell false 1 4 4 := by
  apply transfer
  apply PowerDenominatorFraction.eq_of_aligned
  apply SquareExtension.ext
  all_goals
    apply BoundedSlopePolynomial.eq_of_sample (base := radix) (by decide +kernel)
    · decide +kernel
    · decide +kernel

end SaariVerification.GoldenNumeratorSlopeChecks.BoundedGrid
