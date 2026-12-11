import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube1Data

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkedInnerCube1 (i : Fin 3) : (productsOf denseHighCoefficients).innerCube i 1 = moveFraction den denseDen denseDen_eq.symm (storedInnerCube1 i) := by
  fin_cases i <;> apply eq_of_equalAt <;> decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
