import SaariVerification.FiniteTriangleIndependentScalarGrid

namespace SaariVerification.IndependentPhysicalShape.ScalarGrid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem order4_scale2_angle3 : lhs 2 1 3 = rhs 2 1 3 := by
  apply PowerDenominatorFraction.eq_of_aligned
  apply ScalarVectorPolynomialModel.injective
  apply DenseMonicQuotient.ext
  intro k
  fin_cases k <;> apply BoundedSlopePolynomial.eq_of_sample (base := BoundedGrid.radix) (by decide +kernel)
  all_goals decide +kernel

end SaariVerification.IndependentPhysicalShape.ScalarGrid
