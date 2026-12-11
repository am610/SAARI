import SaariVerification.FiniteTriangleIndependentScale1Angle2JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_y2 : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).y 2 =
    (ofReplayTable table).y 2 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 2) (ofReplayTable table) 2
    (fun _ v P => v.y 2 = P.y 2 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
