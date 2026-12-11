import SaariVerification.FiniteTriangleIndependentScale1Angle1JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_e0 : (localTerms scalars (seedAt 0 1) (ofReplayTable table) 2).e 0 =
    (ofReplayTable table).e 0 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 1) (ofReplayTable table) 2
    (fun _ v P => v.e 0 = P.e 0 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
