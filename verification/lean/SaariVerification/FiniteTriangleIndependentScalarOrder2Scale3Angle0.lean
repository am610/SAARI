import SaariVerification.FiniteTriangleIndependentScalarGrid

namespace SaariVerification.IndependentPhysicalShape.ScalarGrid

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem order2_scale3_angle0 : lhs 0 2 0 = rhs 0 2 0 := by
  apply PowerDenominatorFraction.eq_of_aligned
  apply ScalarVectorPolynomialModel.injective
  apply DenseMonicQuotient.ext
  intro k
  fin_cases k <;> apply BoundedSlopePolynomial.eq_of_sample (base := BoundedGrid.radix) (by decide +kernel)
  all_goals decide +kernel

end SaariVerification.IndependentPhysicalShape.ScalarGrid
