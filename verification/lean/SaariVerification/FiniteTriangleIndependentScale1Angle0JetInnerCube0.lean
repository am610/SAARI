import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube0Data

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkedInnerCube0 (i : Fin 3) : (productsOf denseHighCoefficients).innerCube i 0 = moveFraction den denseDen denseDen_eq.symm (storedInnerCube0 i) := by
  fin_cases i <;> apply eq_of_equalAt <;> decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
