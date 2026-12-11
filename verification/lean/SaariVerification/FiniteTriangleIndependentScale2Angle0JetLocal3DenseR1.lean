import SaariVerification.FiniteTriangleIndependentScale2Angle0JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_r1 : (localTerms scalars (seedAt 1 0) (ofReplayTable table) 2).r 1 =
    (ofReplayTable table).r 1 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 1 0) (ofReplayTable table) 2
    (fun _ v P => v.r 1 = P.r 1 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale2Angle0
