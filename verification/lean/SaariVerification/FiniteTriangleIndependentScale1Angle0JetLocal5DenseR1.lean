import SaariVerification.FiniteTriangleIndependentScale1Angle0JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense5_r1 : (localTerms scalars (seedAt 0 0) (ofReplayTable highTable) 4).r 1 =
    (ofReplayTable highTable).r 1 5 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 0) (ofReplayTable highTable) 4
    (fun _ v P => v.r 1 = P.r 1 5)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
