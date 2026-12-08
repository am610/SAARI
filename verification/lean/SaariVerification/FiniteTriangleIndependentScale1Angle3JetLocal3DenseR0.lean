import SaariVerification.FiniteTriangleIndependentScale1Angle3JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_r0 : (localTerms scalars (seedAt 0 3) (ofReplayTable table) 2).r 0 =
    (ofReplayTable table).r 0 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 3) (ofReplayTable table) 2
    (fun _ v P => v.r 0 = P.r 0 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
