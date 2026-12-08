import SaariVerification.FiniteTriangleIndependentEqualityCheck
import SaariVerification.FiniteTriangleIndependentCommonPolynomialData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem denseMultiplier2_eq : liftSlope denseMultiplier2 = multiplierValue 0 := by
  apply congrArg liftSlope
  apply eq_of_equalProfile
  decide +kernel

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
