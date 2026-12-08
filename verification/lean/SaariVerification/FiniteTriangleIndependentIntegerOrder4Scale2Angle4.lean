import SaariVerification.FiniteTriangleIndependentIntegerGrid

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem order4_scale2_angle4 : lhs 2 1 4 = rhs 2 1 4 := by
  apply PowerDenominatorFraction.eq_of_aligned
  apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
