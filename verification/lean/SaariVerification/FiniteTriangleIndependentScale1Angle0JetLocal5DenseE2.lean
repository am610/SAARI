import SaariVerification.FiniteTriangleIndependentScale1Angle0JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense5_e2 : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).e 2 =
    (ofReplayTable highTable).e 2 5 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 4
    (fun _ v P => v.e 2 = P.e 2 5)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
