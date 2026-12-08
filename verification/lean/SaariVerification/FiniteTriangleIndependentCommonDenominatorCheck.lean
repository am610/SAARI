import SaariVerification.FiniteTriangleIndependentEqualityCheck
import SaariVerification.FiniteTriangleIndependentCommonPolynomialData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem denseDen_eq : denseDen = den := by
  apply eq_of_equalProfile
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
