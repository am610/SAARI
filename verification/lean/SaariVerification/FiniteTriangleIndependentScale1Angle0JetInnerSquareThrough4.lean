import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare3
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquare4

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def cachedInnerSquareThrough4 : Fin 3 → ℕ → PowerDenominatorFraction.Fraction denseDen :=
  productPrefix 4 (fun i j => [moveFraction den denseDen denseDen_eq.symm (storedInnerSquare0 i),moveFraction den denseDen denseDen_eq.symm (storedInnerSquare1 i),moveFraction den denseDen denseDen_eq.symm (storedInnerSquare2 i),moveFraction den denseDen denseDen_eq.symm (storedInnerSquare3 i),moveFraction den denseDen denseDen_eq.symm (storedInnerSquare4 i)].getD j 0) (productsOf denseHighCoefficients).innerSquare

theorem exactInnerSquareThrough4 : (productsOf denseHighCoefficients).innerSquare = cachedInnerSquareThrough4 := by
  symm
  apply productPrefix_eq
  intro i j hj
  interval_cases j
  · exact (checkedInnerSquare0 i).symm
  · exact (checkedInnerSquare1 i).symm
  · exact (checkedInnerSquare2 i).symm
  · exact (checkedInnerSquare3 i).symm
  · exact (checkedInnerSquare4 i).symm
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
