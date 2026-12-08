import SaariVerification.RectangleMixedEighthWitness.LastPosition
import SaariVerification.RectangleClearedTableReplay

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem integerReplay :
    (threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)
      (mixedVelocityDenominatorAt t) t 8).constant.constant.constant = mixedExpectedEighthAt t := by
  rw [threeSquareRemainderAtInteger_eq_mixedInputs]
  dsimp only
  rw [@computeClearedInertia_of_lastRow A _ D x v c 6 T6 P8 table6 nextPosition7]
  decide +kernel



end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
