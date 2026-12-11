import SaariVerification.FiniteTriangleIndependentScale1Angle1JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_wMinus : (localTerms scalars (seedAt 0 1) (ofReplayTable table) 2).wMinus =
    (ofReplayTable table).wMinus 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 0 1) (ofReplayTable table) 2
    (fun _ v P => v.wMinus = P.wMinus 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle1
