import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube0
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube1
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube2
import SaariVerification.FiniteTriangleIndependentScale1Angle0JetInnerCube3

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def cachedInnerCubeThrough3 : Fin 3 → ℕ → PowerDenominatorFraction.Fraction denseDen :=
  productPrefix 3 (fun i j => [moveFraction den denseDen denseDen_eq.symm (storedInnerCube0 i),moveFraction den denseDen denseDen_eq.symm (storedInnerCube1 i),moveFraction den denseDen denseDen_eq.symm (storedInnerCube2 i),moveFraction den denseDen denseDen_eq.symm (storedInnerCube3 i)].getD j 0) (productsOf denseHighCoefficients).innerCube

theorem exactInnerCubeThrough3 : (productsOf denseHighCoefficients).innerCube = cachedInnerCubeThrough3 := by
  symm
  apply productPrefix_eq
  intro i j hj
  interval_cases j
  · exact (checkedInnerCube0 i).symm
  · exact (checkedInnerCube1 i).symm
  · exact (checkedInnerCube2 i).symm
  · exact (checkedInnerCube3 i).symm
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
