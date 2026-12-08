import SaariVerification.RectangleMixedEighthWitness.Data1
import SaariVerification.RectangleMixedEighthWitness.Row0

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition1 :
    Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D c 0) a)) = P2 := by
  decide +kernel

theorem nextCube1 :
    Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D c 0) i)) = W1 := by
  decide +kernel

theorem table1 : computeClearedTable D x v c 1 = T1 := by
  rw [computeClearedTable, table0]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D c 0) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D c 0) i))) =
      (P2, W1) := Prod.ext nextPosition1 nextCube1
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T0.positions.push rows.1) (T0.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
