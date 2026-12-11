import SaariVerification.FiniteTriangleIndependentEqualityCheck
import SaariVerification.FiniteTriangleIndependentCommonPolynomialData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem denseMultiplier4_eq : liftSlope denseMultiplier4 = multiplierValue 2 := by
  apply congrArg liftSlope
  apply eq_of_equalProfile
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
