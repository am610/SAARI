import SaariVerification.RectangleMixedEighthWitness.Data5
import SaariVerification.RectangleMixedEighthWitness.Row4

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition5 :
    Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D c 4) a)) = P6 := by
  decide +kernel

theorem nextCube5 :
    Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D c 4) i)) = W5 := by
  decide +kernel

theorem table5 : computeClearedTable D x v c 5 = T5 := by
  rw [computeClearedTable, table4]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D c 4) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D c 4) i))) =
      (P6, W5) := Prod.ext nextPosition5 nextCube5
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T4.positions.push rows.1) (T4.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
