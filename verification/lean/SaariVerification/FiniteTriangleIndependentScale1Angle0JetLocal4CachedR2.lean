import SaariVerification.FiniteTriangleIndependentScale1Angle0JetProductsLength3

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem cached4_R2 : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).r 2 =
    (ofReplayTable highTable).r 2 4 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 3
    (fun _ v Q => v.r 2 = Q.r 2 4)
  change (localTerms _ _ denseHighCoefficients 3).r 2 = denseHighCoefficients.r 2 4
  rw [localTerms_of_products _ _ _ _ _ checkedProductsLength3]
  apply eq_of_equalAt
  decide +kernel
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
