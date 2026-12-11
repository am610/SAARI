import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterCube1Data

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkedOuterCube1 (i : Fin 3) : (productsOf denseHighCoefficients).outerCube i 1 = moveFraction den denseDen denseDen_eq.symm (storedOuterCube1 i) := by
  fin_cases i <;> apply eq_of_equalAt <;> decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
