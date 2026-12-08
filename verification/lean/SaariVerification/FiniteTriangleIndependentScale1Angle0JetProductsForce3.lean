import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCubeThrough3
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterCubeThrough2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def productsForce3 : Products (PowerDenominatorFraction.Fraction denseDen) :=
  { productsOf denseHighCoefficients with innerCube := cachedInnerCubeThrough3, outerCube := cachedOuterCubeThrough2 }

theorem checkedProductsForce3 : productsOf denseHighCoefficients = productsForce3 := by
  unfold productsForce3
  rw [← exactInnerCubeThrough3,← exactOuterCubeThrough2]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
