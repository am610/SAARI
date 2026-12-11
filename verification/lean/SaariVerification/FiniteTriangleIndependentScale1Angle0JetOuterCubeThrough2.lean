import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterCube0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterCube1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetOuterCube2

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def cachedOuterCubeThrough2 : Fin 3 → ℕ → PowerDenominatorFraction.Fraction denseDen :=
  productPrefix 2 (fun i j => [moveFraction den denseDen denseDen_eq.symm (storedOuterCube0 i),moveFraction den denseDen denseDen_eq.symm (storedOuterCube1 i),moveFraction den denseDen denseDen_eq.symm (storedOuterCube2 i)].getD j 0) (productsOf denseHighCoefficients).outerCube

theorem exactOuterCubeThrough2 : (productsOf denseHighCoefficients).outerCube = cachedOuterCubeThrough2 := by
  symm
  apply productPrefix_eq
  intro i j hj
  interval_cases j
  · exact (checkedOuterCube0 i).symm
  · exact (checkedOuterCube1 i).symm
  · exact (checkedOuterCube2 i).symm
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
