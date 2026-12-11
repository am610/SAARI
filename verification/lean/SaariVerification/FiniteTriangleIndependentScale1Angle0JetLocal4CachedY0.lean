import SaariVerification.FiniteTriangleIndependentScale1Angle0JetProductsForce3

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cached4_Y0 : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).y 0 =
    (ofReplayTable highTable).y 0 4 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 3
    (fun _ v Q => v.y 0 = Q.y 0 4)
  change (localTerms _ _ denseHighCoefficients 3).y 0 = denseHighCoefficients.y 0 4
  rw [localTerms_of_products _ _ _ _ _ checkedProductsForce3]
  apply eq_of_equalAt
  decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
