import SaariVerification.FiniteTriangleIndependentScale1Angle2JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_x0 : (localTerms scalars (seedAt 0 2) (ofReplayTable table) 2).x 0 =
    (ofReplayTable table).x 0 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 2) (ofReplayTable table) 2
    (fun _ v P => v.x 0 = P.x 0 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle2
