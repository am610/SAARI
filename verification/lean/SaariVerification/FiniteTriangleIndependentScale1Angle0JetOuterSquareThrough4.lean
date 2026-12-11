import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquare0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquare1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquare2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquare3
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquare4

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def cachedOuterSquareThrough4 : Fin 3 → ℕ → PowerDenominatorFraction.Fraction denseDen :=
  productPrefix 4 (fun i j => [moveFraction den denseDen denseDen_eq.symm (storedOuterSquare0 i),moveFraction den denseDen denseDen_eq.symm (storedOuterSquare1 i),moveFraction den denseDen denseDen_eq.symm (storedOuterSquare2 i),moveFraction den denseDen denseDen_eq.symm (storedOuterSquare3 i),moveFraction den denseDen denseDen_eq.symm (storedOuterSquare4 i)].getD j 0) (productsOf denseHighCoefficients).outerSquare

theorem exactOuterSquareThrough4 : (productsOf denseHighCoefficients).outerSquare = cachedOuterSquareThrough4 := by
  symm
  apply productPrefix_eq
  intro i j hj
  interval_cases j
  · exact (checkedOuterSquare0 i).symm
  · exact (checkedOuterSquare1 i).symm
  · exact (checkedOuterSquare2 i).symm
  · exact (checkedOuterSquare3 i).symm
  · exact (checkedOuterSquare4 i).symm
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
