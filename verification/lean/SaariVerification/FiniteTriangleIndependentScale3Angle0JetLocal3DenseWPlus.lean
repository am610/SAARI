import SaariVerification.FiniteTriangleIndependentScale3Angle0JetData
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle0
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem dense3_wPlus : (localTerms scalars (seedAt 2 0) (ofReplayTable table) 2).wPlus =
    (ofReplayTable table).wPlus 3 := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt 2 0) (ofReplayTable table) 2
    (fun _ v P => v.wPlus = P.wPlus 3)
  apply eq_of_equalAt
  decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale3Angle0
