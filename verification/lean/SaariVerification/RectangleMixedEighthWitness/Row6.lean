import SaariVerification.RectangleMixedEighthWitness.Data6
import SaariVerification.RectangleMixedEighthWitness.Row5

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition6 :
    Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D c 5) a)) = P7 := by
  decide +kernel

theorem nextCube6 :
    Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D c 5) i)) = W6 := by
  decide +kernel

theorem table6 : computeClearedTable D x v c 6 = T6 := by
  rw [computeClearedTable, table5]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D c 5) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D c 5) i))) =
      (P7, W6) := Prod.ext nextPosition6 nextCube6
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T5.positions.push rows.1) (T5.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
