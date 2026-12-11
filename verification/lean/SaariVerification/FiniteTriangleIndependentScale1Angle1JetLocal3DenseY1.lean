import SaariVerification.FiniteTriangleIndependentScale1Angle1JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_y1 : (localTerms scalars (seedAt 0 1) (ofReplayTable table) 2).y 1 =
    (ofReplayTable table).y 1 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 1) (ofReplayTable table) 2
    (fun _ v P => v.y 1 = P.y 1 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
