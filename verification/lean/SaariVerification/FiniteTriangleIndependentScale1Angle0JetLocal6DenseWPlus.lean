import SaariVerification.FiniteTriangleIndependentScale1Angle0JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense6_wPlus : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 5).wPlus =
    (ofReplayTable highTable).wPlus 6 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 5
    (fun _ v P => v.wPlus = P.wPlus 6)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
