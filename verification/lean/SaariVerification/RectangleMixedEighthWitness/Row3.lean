import SaariVerification.RectangleMixedEighthWitness.Data3
import SaariVerification.RectangleMixedEighthWitness.Row2

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition3 :
    Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D c 2) a)) = P4 := by
  decide +kernel

theorem nextCube3 :
    Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D c 2) i)) = W3 := by
  decide +kernel

theorem table3 : computeClearedTable D x v c 3 = T3 := by
  rw [computeClearedTable, table2]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D c 2) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D c 2) i))) =
      (P4, W3) := Prod.ext nextPosition3 nextCube3
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T2.positions.push rows.1) (T2.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
