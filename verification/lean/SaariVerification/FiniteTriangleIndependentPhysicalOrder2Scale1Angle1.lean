import SaariVerification.FiniteTriangleIndependentBoundedSlope

namespace SaariVerification.IndependentPhysicalShape.BoundedGrid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem order2_scale1_angle1 : lhs 0 0 1 = rhs 0 0 1 := by
  apply PowerDenominatorFraction.eq_of_aligned
  apply DenseMonicQuotient.ext
  intro k
  fin_cases k <;> apply BoundedSlopePolynomial.eq_of_sample (base := radix) (by decide +kernel)
  all_goals decide +kernel

end SaariVerification.IndependentPhysicalShape.BoundedGrid
