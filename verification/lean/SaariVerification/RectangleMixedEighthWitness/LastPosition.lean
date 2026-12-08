import SaariVerification.RectangleMixedEighthWitness.Data7
import SaariVerification.RectangleMixedEighthWitness.Row6

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000


theorem nextPosition7 :
    Vector.ofFn (fun a => Vector.ofFn ((T6.toState.clearedNextPosition D c 6) a)) = P8 := by
  decide +kernel


end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
