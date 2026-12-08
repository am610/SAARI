import SaariVerification.FiniteTriangleIndependentScale1Angle0JetProductsForce3

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cached4_WMinus : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).wMinus =
    (ofReplayTable highTable).wMinus 4 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 3
    (fun _ v Q => v.wMinus = Q.wMinus 4)
  change (localTerms _ _ denseHighCoefficients 3).wMinus = denseHighCoefficients.wMinus 4
  rw [localTerms_of_products _ _ _ _ _ checkedProductsForce3]
  apply eq_of_equalAt
  decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
