import SaariVerification.FiniteTriangleIndependentScale1Angle1JetHighData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense6_wMinus : (localTerms scalars (seedAt 0 1) (ofReplayTable highTable) 5).wMinus =
    (ofReplayTable highTable).wMinus 6 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 1) (ofReplayTable highTable) 5
    (fun _ v P => v.wMinus = P.wMinus 6)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
