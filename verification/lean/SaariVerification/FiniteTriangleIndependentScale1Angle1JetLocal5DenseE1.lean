import SaariVerification.FiniteTriangleIndependentScale1Angle1JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense5_e1 : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 4).e 1 =
    (ofReplayTable highTable).e 1 5 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 1) (ofReplayTable highTable) 4
    (fun _ v P => v.e 1 = P.e 1 5)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
