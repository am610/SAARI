import SaariVerification.FiniteTriangleIndependentScale1Angle0JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense4_e0 : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 3).e 0 =
    (ofReplayTable highTable).e 0 4 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 3
    (fun _ v P => v.e 0 = P.e 0 4)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
