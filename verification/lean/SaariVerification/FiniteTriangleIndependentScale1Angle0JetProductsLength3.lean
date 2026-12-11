import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerSquareThrough4
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterSquareThrough4

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def productsLength3 : Products (PowerDenominatorFraction.Fraction denseDen) :=
  { productsOf denseHighCoefficients with innerSquare := cachedInnerSquareThrough4, outerSquare := cachedOuterSquareThrough4 }

theorem checkedProductsLength3 : productsOf denseHighCoefficients = productsLength3 := by
  unfold productsLength3
  rw [← exactInnerSquareThrough4,← exactOuterSquareThrough4]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
