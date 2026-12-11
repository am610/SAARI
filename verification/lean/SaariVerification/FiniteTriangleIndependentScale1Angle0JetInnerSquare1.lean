import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare1Data

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkedInnerSquare1 (i : Fin 3) : (productsOf denseHighCoefficients).innerSquare i 1 = moveFraction den denseDen denseDen_eq.symm (storedInnerSquare1 i) := by
  fin_cases i <;> apply eq_of_equalAt <;> decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
