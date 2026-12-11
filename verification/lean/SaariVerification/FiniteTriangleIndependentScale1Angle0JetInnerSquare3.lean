import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare3Data

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem checkedInnerSquare3 (i : Fin 3) : (productsOf denseHighCoefficients).innerSquare i 3 = moveFraction den denseDen denseDen_eq.symm (storedInnerSquare3 i) := by
  fin_cases i <;> apply eq_of_equalAt <;> decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
